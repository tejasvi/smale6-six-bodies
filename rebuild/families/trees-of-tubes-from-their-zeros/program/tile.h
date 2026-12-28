// tile.h: the numbers of one tile, computed from its box and its zero.
// A tile is a small box of the two parameters x2, x3 (centre and half widths, whole numbers in units of 2^-80) and one zero of seven polynomial
// equations in seven unknowns.  Its text holds: seven polynomials of degree 3 in the two parameters around the zero; an approximate inverse of the
// Jacobian matrix with its two slopes; and radii and scales with which the kernel's test succeeds.
//   witness()  polynomials and inverse, in double precision, single operations in a fixed order: the same digits on every processor
//   radii()    radii and scales, by the same exact whole-number arithmetic as the test itself
// The products and the inverse of small matrices do their single operations in the same order as OpenBLAS (Copyright (c) 2011-2014, The OpenBLAS Project),
// the library behind numpy, with which the texts were made first.  Its licence, BSD-3-Clause, stands in OPENBLAS_LICENSE.txt beside this file.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <map>
#include <string>
#include <tuple>
#include <vector>
typedef __int128 I;
typedef unsigned __int128 U;
static const I ONE = (I)1 << 80;
struct Z { double r, i; };                       // a complex number in double precision
static inline double fma_(double a, double b, double c) { return __builtin_fma(a, b, c); }

// ---------------------------------------------------------------- the seven equations as expressions, equal expressions once
enum Op { VAR, PX, PT, CST, ADD, SUB, NEG, MUL, SQ, CB, SCI, HALF, MULI };
struct Node { Op op; int a, b, re, im; };
struct Chart {
  const char *lib, *rows, *spec;                  // names of the chart in the Lean library
  std::vector<Node> N;
  std::map<std::tuple<int, int, int, int, int>, int> ix;
  int ROW[7], JAC[7][7];
  std::vector<int> useF, useJ, use3, use5;        // the expressions that are needed for the equations, for the matrix, for rows 0-4, for rows 5-6
  int let(Op op, int a = 0, int b = 0, int re = 0, int im = 0) {
    auto k = std::make_tuple((int)op, a, b, re, im);
    auto f = ix.find(k);
    if (f != ix.end()) return f->second;
    N.push_back({op, a, b, re, im});
    return ix[k] = (int)N.size() - 1;
  }
  int cst(int re, int im = 0) { return let(CST, 0, 0, re, im); }
  int add(int a, int b) { return let(ADD, a, b); }
  int sub(int a, int b) { return let(SUB, a, b); }
  int mul(int a, int b) { return let(MUL, a, b); }
  int neg(int a) { return let(NEG, a); }
  int sq(int a) { return let(SQ, a); }
  int cb(int a) { return let(CB, a); }
  int half(int a) { return let(HALF, a); }
  int mulI(int a) { return let(MULI, a); }
  int sci(int k, int a) { return let(SCI, a, 0, k); }
  bool isZ(int e) { return N[e].op == CST && !N[e].re && !N[e].im; }
  int diff(int j, int e) {                        // derivative by unknown j
    Node n = N[e];
    int z = cst(0), d, f;
    switch (n.op) {
      case VAR: return n.a == j ? cst(1) : z;
      case PX: case PT: case CST: return z;
      case ADD: d = diff(j, n.a), f = diff(j, n.b); return isZ(d) ? f : isZ(f) ? d : add(d, f);
      case SUB: d = diff(j, n.a), f = diff(j, n.b); return isZ(f) ? d : isZ(d) ? neg(f) : sub(d, f);
      case NEG: d = diff(j, n.a); return isZ(d) ? z : neg(d);
      case MUL:
        d = diff(j, n.a), f = diff(j, n.b);
        d = isZ(d) || isZ(n.b) ? z : mul(d, n.b);
        f = isZ(n.a) || isZ(f) ? z : mul(n.a, f);
        return isZ(d) ? f : isZ(f) ? d : add(d, f);
      case SQ: d = diff(j, n.a); return isZ(d) ? z : mul(sci(2, n.a), d);
      case CB: d = diff(j, n.a); return isZ(d) ? z : mul(sci(3, sq(n.a)), d);
      case SCI: d = diff(j, n.a); return isZ(d) ? z : sci(n.re, d);
      case HALF: d = diff(j, n.a); return isZ(d) ? z : half(d);
      case MULI: d = diff(j, n.a); return isZ(d) ? z : mulI(d);
    }
    abort();
  }
  std::vector<int> need(std::vector<int> top) {
    std::vector<char> m(N.size(), 0);
    for (int t : top) m[t] = 1;
    for (int i = (int)N.size() - 1; i >= 0; i--) if (m[i]) {
      Op o = N[i].op;
      if (o == VAR || o == PX || o == PT || o == CST) continue;
      m[N[i].a] = 1;
      if (o == ADD || o == SUB || o == MUL) m[N[i].b] = 1;
    }
    std::vector<int> r;
    for (size_t i = 0; i < N.size(); i++) if (m[i]) r.push_back((int)i);
    return r;
  }
  Chart(const char* lib_, const char* rows_, const char* spec_, char kind, bool turned) : lib(lib_), rows(rows_), spec(spec_) {
    int w[7];
    for (int k = 0; k < 7; k++) w[k] = let(VAR, k);
    int h = w[0], u = w[1], a = w[2], b = w[3], c = w[4], d = w[5], e = w[6], x2 = let(PX), x3 = let(PT), i = cst(0, 1), ni = cst(0, -1), c4 = cst(4), c1 = cst(1);
    if (kind == '1' && turned) h = mulI(h), a = neg(mulI(a)), b = neg(mulI(b)), e = neg(mulI(e));
    if (kind == '2' && turned) h = mulI(h), c = neg(mulI(c)), d = neg(mulI(d)), e = neg(mulI(e));
    if (kind == '1') {                            // W2 -> infinity
      int h2 = sq(h), h3 = cb(h);
      ROW[0] = add(mul(mul(sq(a), sub(i, x2)), sub(mul(i, h2), c1)), c4);
      ROW[1] = add(mul(mul(sq(b), sub(ni, x2)), sub(mul(ni, h2), c1)), c4);
      ROW[2] = add(mul(mul(sq(c), sub(i, x3)), sub(i, u)), c4);
      ROW[3] = add(mul(mul(sq(d), sub(ni, x3)), sub(ni, u)), c4);
      ROW[4] = add(mul(mul(sq(e), sub(x2, x3)), sub(c1, mul(u, h2))), c4);
      int im = mulI(sub(x3, mul(h2, mul(x2, u)))), base = add(c1, mul(h2, sub(sub(x3, x2), u)));
      int e1 = half(add(base, im)), e0 = half(sub(base, im)), A = cb(a), B = cb(b), C = cb(c), D = cb(d), E = cb(e);
      ROW[5] = sub(mul(e1, sub(mul(h3, A), C)), mul(e0, sub(mul(h3, B), D)));
      ROW[6] = sub(mul(im, sub(mul(A, D), E)), mul(sub(mul(e1, A), mul(e0, B)), add(sub(D, c1), mul(h3, sub(A, E)))));
    } else if (kind == '2') {                     // W3 -> infinity
      int h2 = sq(h), h3 = cb(h);
      ROW[0] = add(mul(mul(sq(a), sub(i, x2)), sub(i, u)), c4);
      ROW[1] = add(mul(mul(sq(b), sub(ni, x2)), sub(ni, u)), c4);
      ROW[2] = add(mul(mul(sq(c), sub(i, x3)), sub(mul(i, h2), c1)), c4);
      ROW[3] = add(mul(mul(sq(d), sub(ni, x3)), sub(mul(ni, h2), c1)), c4);
      ROW[4] = add(mul(mul(sq(e), sub(x2, x3)), sub(mul(u, h2), c1)), c4);
      int im = mulI(sub(mul(x3, mul(h2, u)), x2)), base = sub(mul(h2, add(sub(u, x2), x3)), c1);
      int f1 = half(add(base, im)), f0 = half(sub(base, im)), A = cb(a), B = cb(b), C = cb(c), D = cb(d), E = cb(e);
      ROW[5] = sub(mul(f1, sub(A, mul(h3, C))), mul(f0, sub(B, mul(h3, D))));
      ROW[6] = sub(sub(mul(im, sub(mul(A, D), E)), mul(sub(mul(f1, A), mul(f0, B)), sub(D, E))), mul(sub(A, c1), sub(mul(f1, C), mul(f0, D))));
    } else if (kind == '3') {                     // both, their quotient finite
      int h2 = sq(h);
      ROW[0] = add(mul(mul(sq(a), sub(i, x2)), sub(mul(i, h2), c1)), c4);
      ROW[1] = add(mul(mul(sq(b), sub(ni, x2)), sub(mul(ni, h2), c1)), c4);
      ROW[2] = add(mul(mul(sq(c), sub(i, x3)), sub(mul(i, h2), u)), c4);
      ROW[3] = add(mul(mul(sq(d), sub(ni, x3)), sub(mul(ni, h2), u)), c4);
      ROW[4] = add(mul(mul(sq(e), sub(x2, x3)), sub(c1, u)), c4);
      int base = add(sub(c1, u), mul(h2, sub(x3, x2))), im = mulI(sub(x3, mul(x2, u)));
      int g1 = half(add(base, im)), g0 = half(sub(base, im)), A = cb(a), B = cb(b), C = cb(c), D = cb(d), E = cb(e), h3 = cb(h);
      ROW[5] = sub(mul(g1, sub(A, C)), mul(g0, sub(B, D)));
      ROW[6] = sub(mul(im, sub(mul(mul(h3, A), D), E)), mul(sub(mul(g1, A), mul(g0, B)), sub(mul(h3, sub(add(A, D), E)), c1)));
    } else {                                      // kind 5: finite, the distance 2-3 may go to infinity
      int W2 = add(h, u), A0 = add(sub(h, x2), x3), B0 = sub(mul(x3, W2), mul(x2, u)), iB = mulI(B0), d0 = half(sub(A0, iB)), d1 = half(add(A0, iB));
      int A = cb(a), B = cb(b), C = cb(c), D = cb(d), n = sub(mul(d1, A), mul(d0, B));
      ROW[0] = add(mul(sq(a), mul(sub(i, x2), sub(i, W2))), c4);
      ROW[1] = add(mul(sq(b), mul(sub(ni, x2), sub(ni, W2))), c4);
      ROW[2] = add(mul(sq(c), mul(sub(i, x3), sub(i, u))), c4);
      ROW[3] = add(mul(sq(d), mul(sub(ni, x3), sub(ni, u))), c4);
      ROW[4] = sub(mul(sub(x3, x2), h), sci(4, sq(e)));
      ROW[5] = sub(mul(d1, sub(A, C)), mul(d0, sub(B, D)));
      ROW[6] = add(sub(n, iB), mul(cb(e), sub(mul(iB, mul(A, D)), mul(n, sub(add(A, D), c1)))));
    }
    std::vector<int> all;
    for (int k = 0; k < 7; k++) for (int j = 0; j < 7; j++) all.push_back(JAC[k][j] = diff(j, ROW[k]));
    useJ = need(all);
    useF = need(std::vector<int>(ROW, ROW + 7));
    use3 = need(std::vector<int>(ROW, ROW + 5));
    use5 = need(std::vector<int>(ROW + 5, ROW + 7));
  }
};
static const Chart CHARTS[8] = {{"CTK.E1V1", "R1", "E1C", '1', false}, {"CTK.E1V1", "R1N", "E1NC", '1', true}, {"CTK.E2V1", "R2", "E2C", '2', false}, {"CTK.E2V1", "R2N", "E2NC", '2', true},
                                {"CTK.E3V1", "R3", "E3C", '3', false}, {"CTK.E3SV1", "R3S", "E3SC", '3', false}, {"CTK.E3KV1", "R3K", "E3KC", '3', false}, {"CTK.E5V1", "R5", "E5C", '5', false}};
static const int SIG[7] = {0, 1, 3, 2, 5, 4, 6};  // the exchange of the unknowns under the mirror image

// ---------------------------------------------------------------- double precision
static inline Z zmul(Z a, Z b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline Z zadd(Z a, Z b) { return {a.r + b.r, a.i + b.i}; }
static inline Z zsub(Z a, Z b) { return {a.r - b.r, a.i - b.i}; }
static void eval(const Chart& C, const std::vector<int>& use, const Z* w, double x, double y, std::vector<Z>& v) {
  v.resize(C.N.size());
  for (int k : use) {
    const Node& n = C.N[k];
    switch (n.op) {
      case VAR: v[k] = w[n.a]; break;
      case PX: v[k] = {x, 0}; break;
      case PT: v[k] = {y, 0}; break;
      case CST: v[k] = {(double)n.re, (double)n.im}; break;
      case ADD: v[k] = zadd(v[n.a], v[n.b]); break;
      case SUB: v[k] = zsub(v[n.a], v[n.b]); break;
      case NEG: v[k] = {-v[n.a].r, -v[n.a].i}; break;
      case MUL: v[k] = zmul(v[n.a], v[n.b]); break;
      case SQ: v[k] = zmul(v[n.a], v[n.a]); break;
      case CB: v[k] = zmul(v[n.a], zmul(v[n.a], v[n.a])); break;
      case SCI: v[k] = {n.re * v[n.a].r, n.re * v[n.a].i}; break;
      case HALF: v[k] = {v[n.a].r / 2, v[n.a].i / 2}; break;
      case MULI: v[k] = {-v[n.a].i, v[n.a].r}; break;
    }
  }
}
struct M7 { Z a[7][7]; };
static M7 jacobian(const Chart& C, const Z* w, double x, double y) {
  static thread_local std::vector<Z> v;
  eval(C, C.useJ, w, x, y, v);
  M7 m;
  for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) m.a[i][j] = v[C.JAC[i][j]];
  return m;
}
static void values(const Chart& C, const Z* w, double x, double y, Z* f) {
  static thread_local std::vector<Z> v;
  eval(C, C.useF, w, x, y, v);
  for (int i = 0; i < 7; i++) f[i] = v[C.ROW[i]];
}
// monomials 1, u, v, uu, uv, vv, uuu, ..: PAIR[k] = the pairs (i, j) whose product is monomial k, i ascending
static std::vector<std::pair<int, int>> PAIR[21];
static void monomials() {
  int x[21], y[21], n = 0;
  for (int d = 0; d < 6; d++) for (int b = 0; b <= d; b++) x[n] = d - b, y[n++] = b;
  for (int i = 0; i < 21; i++) for (int j = 0; j < 21; j++) for (int k = 0; k < 21; k++) if (x[i] + x[j] == x[k] && y[i] + y[j] == y[k]) PAIR[k].push_back({i, j});
}
struct P3 { Z a[10]; };
static P3 pmul(const P3& a, const P3& b) {
  P3 r;
  for (int k = 0; k < 10; k++) {
    Z s = {0, 0};
    bool first = true;
    for (auto& p : PAIR[k]) {
      Z t = zmul(a.a[p.first], b.a[p.second]);
      s = first ? t : zadd(s, t);
      first = false;
    }
    r.a[k] = s;
  }
  return r;
}
static void values3(const Chart& C, const P3* w, const P3& x, const P3& y, P3* f) {      // the equations on polynomials of degree 3
  static thread_local std::vector<P3> v;
  v.resize(C.N.size());
  for (int k : C.useF) {
    const Node& n = C.N[k];
    P3 &r = v[k], &p = v[n.a], &q = v[n.b];
    switch (n.op) {
      case VAR: r = w[n.a]; break;
      case PX: r = x; break;
      case PT: r = y; break;
      case CST: memset(&r, 0, sizeof r); r.a[0] = {(double)n.re, (double)n.im}; break;
      case ADD: for (int i = 0; i < 10; i++) r.a[i] = zadd(p.a[i], q.a[i]); break;
      case SUB: for (int i = 0; i < 10; i++) r.a[i] = zsub(p.a[i], q.a[i]); break;
      case NEG: for (int i = 0; i < 10; i++) r.a[i] = {-p.a[i].r, -p.a[i].i}; break;
      case MUL: r = pmul(p, q); break;
      case SQ: r = pmul(p, p); break;
      case CB: r = pmul(pmul(p, p), p); break;
      case HALF: for (int i = 0; i < 10; i++) r.a[i] = {p.a[i].r / 2, p.a[i].i / 2}; break;
      case SCI: for (int i = 0; i < 10; i++) r.a[i] = {n.re * p.a[i].r, n.re * p.a[i].i}; break;
      case MULI: for (int i = 0; i < 10; i++) r.a[i] = {-p.a[i].i, p.a[i].r}; break;
    }
  }
  for (int i = 0; i < 7; i++) f[i] = v[C.ROW[i]];
}

// ---------------------------------------------------------------- inverse and products of small matrices, in the order of the library that was used
// two kinds of processors were used; sky = with AVX-512, else without it
static inline Z lmul(Z a, Z b, bool sky) {
  if (sky) return {fma_(a.r, b.r, -(a.i * b.i)), fma_(a.r, b.i, a.i * b.r)};
  return zmul(a, b);
}
static Z dot(const Z* a, int sa, const Z* b, int sb, int n, int form) {
  if (form == 0) {
    double p = 0, q = 0, r = 0, s = 0;
    for (int k = 0; k < n; k++) {
      Z x = a[k * sa], y = b[k * sb];
      if (!k) p = x.r * y.r, q = x.i * y.i, r = x.i * y.r, s = x.r * y.i;
      else p = fma_(x.r, y.r, p), q = fma_(x.i, y.i, q), r = fma_(x.i, y.r, r), s = fma_(x.r, y.i, s);
    }
    return {p - q, r + s};
  }
  double c = 0, d = 0;
  if (form == 1) {
    for (int k = 0; k < n; k++) {
      Z x = a[k * sa], y = b[k * sb];
      c = fma_(x.i, y.i, -fma_(x.r, y.r, -c));
      d = fma_(x.r, y.i, fma_(x.i, y.r, d));
    }
    return {-c, d};
  }
  for (int k = 0; k < n; k++) {
    Z x = a[k * sa], y = b[k * sb];
    c = fma_(x.r, y.r, -fma_(x.i, y.i, -c));
    d = fma_(x.i, y.r, fma_(x.r, y.i, d));
  }
  return {c, d};
}
static void product(const Z* A, int n, int k, const Z* B, int m, Z* out, bool sky) {   // n x k times k x m, by rows
  for (int j = 0; j < n;) {
    int g = n - j >= 6 ? 6 : n - j >= 2 ? 2 : 1;
    for (int i = 0; i < m; i++) {
      bool four = i < m - m % 4;
      int f = sky ? (four ? 0 : 2) : (four && g >= 4 ? 1 : 0);
      for (int h = j; h < j + g; h++) out[h * m + i] = dot(B + i, m, A + h * k, 1, k, f);
    }
    j += g;
  }
}
static void times(const Z* A, int rows, int n, const Z* x, int sx, Z* out, bool sky) {  // matrix by rows times one column
  int m = n - n % 4;
  for (int t = 0; t < rows; t++) {
    const Z* a = A + t * n;
    double p[2][2] = {{0, 0}, {0, 0}}, q[2][2] = {{0, 0}, {0, 0}};
    for (int i = 0; i < m; i++) {
      int l = i % 2;
      Z v = x[i * sx];
      p[l][0] = fma_(a[i].r, v.r, p[l][0]), p[l][1] = fma_(a[i].i, v.r, p[l][1]);
      q[l][0] = fma_(a[i].i, v.i, q[l][0]), q[l][1] = fma_(a[i].r, v.i, q[l][1]);
    }
    double r = (p[0][0] - q[0][0]) + (p[1][0] - q[1][0]), s = (p[0][1] + q[0][1]) + (p[1][1] + q[1][1]);
    if (m < n) {
      double u = 0, w = 0;
      for (int i = m; i < n; i++) {
        Z z = lmul(a[i], x[i * sx], sky);
        u = i == m ? z.r : u + z.r, w = i == m ? z.i : w + z.i;
      }
      r = m ? r + u : u, s = m ? s + w : w;
    }
    out[t] = {r, s};
  }
}
static Z reciprocal(Z a, bool sky) {
  if (fabs(a.r) >= fabs(a.i)) {
    double q = a.i / a.r, d = 1.0 / (a.r * (sky ? fma_(q, q, 1.0) : 1.0 + q * q));
    return {d, -q * d};
  }
  double q = a.r / a.i, d = 1.0 / (a.i * (sky ? fma_(q, q, 1.0) : 1.0 + q * q));
  return {q * d, -d};
}
struct LU { Z a[7][7]; int piv[7]; };              // a[column][row]
static void factor(const M7& M, LU& L, bool sky) {
  const int n = 7;
  for (int j = 0; j < n; j++) for (int i = 0; i < n; i++) L.a[j][i] = M.a[i][j];
  for (int j = 0; j < n; j++) {
    Z* b = L.a[j];
    for (int i = 0; i < j; i++) std::swap(b[i], b[L.piv[i]]);
    for (int i = 0; i < j; i++) {
      Z x = {-b[i].r, -b[i].i};
      for (int t = i + 1; t < j; t++) b[t] = zadd(b[t], lmul(x, L.a[i][t], sky));
    }
    if (j) {
      int m = n - j;
      for (int t = j; t < n; t++) {
        double yr = 0, yi = 0;
        if (t < n - m % 4) {
          for (int s = 0; s < j;) {
            int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1;
            Z u = dot(&L.a[s][t], 7, b + s, 1, g, 0);
            yr += u.r, yi += u.i, s += g;
          }
        } else
          for (int c = 0; c < j; c++) {
            Z u = lmul(L.a[c][t], b[c], sky);
            yr += u.r, yi += u.i;
          }
        b[t] = {b[t].r - yr, b[t].i - yi};
      }
    }
    int p = j;
    for (int t = j + 1; t < n; t++) if (fabs(b[t].r) + fabs(b[t].i) > fabs(b[p].r) + fabs(b[p].i)) p = t;
    L.piv[j] = p;
    if (p != j) for (int c = 0; c <= j; c++) std::swap(L.a[c][j], L.a[c][p]);
    Z q = reciprocal(b[j], false);
    for (int t = j + 1; t < n; t++) b[t] = lmul(q, b[t], false);
  }
}
static void back(const LU& L, Z* c, bool sky) {
  static const int lo[3] = {0, 4, 6}, hi[3] = {4, 6, 7};
  Z dg[7];
  for (int j = 0; j < 7; j++) dg[j] = reciprocal(L.a[j][j], sky);
  for (int k = 0; k < 3; k++) {
    if (lo[k]) for (int t = lo[k]; t < hi[k]; t++) c[t] = zsub(c[t], dot(&L.a[0][t], 7, c, 1, lo[k], hi[k] - lo[k] == 4 || !sky ? 0 : 2));
    for (int s = lo[k]; s < hi[k]; s++) {
      Z v = c[s] = lmul({1.0, 0.0}, c[s], sky);
      for (int t = s + 1; t < hi[k]; t++) c[t] = zsub(c[t], lmul(v, L.a[s][t], sky));
    }
  }
  for (int k = 2; k >= 0; k--) {
    if (hi[k] < 7) for (int t = lo[k]; t < hi[k]; t++) c[t] = zsub(c[t], dot(&L.a[hi[k]][t], 7, c + hi[k], 1, 7 - hi[k], hi[k] - lo[k] == 4 || !sky ? 0 : 2));
    for (int s = hi[k] - 1; s >= lo[k]; s--) {
      Z v = c[s] = lmul(dg[s], c[s], sky);
      for (int t = lo[k]; t < s; t++) c[t] = zsub(c[t], lmul(v, L.a[s][t], sky));
    }
  }
}
static M7 inverse(const M7& M, bool sky) {
  LU L;
  factor(M, L, sky);
  M7 X;
  for (int j = 0; j < 7; j++) {
    Z c[7];
    for (int i = 0; i < 7; i++) c[i] = {i == j ? 1.0 : 0.0, 0.0};
    for (int i = 0; i < 7; i++) std::swap(c[i], c[L.piv[i]]);
    back(L, c, sky);
    for (int i = 0; i < 7; i++) X.a[i][j] = c[i];
  }
  return X;
}
static M7 product(const M7& A, const M7& B, bool sky) {
  M7 r;
  product(&A.a[0][0], 7, 7, &B.a[0][0], 7, &r.a[0][0], sky);
  return r;
}

// ---------------------------------------------------------------- polynomials and inverse of one tile
struct Tile {
  I box[4];                        // x2c, hw2, x3c, hw3
  I z[7][10][2];                   // zCub
  I y[7][7][3][2];                 // Y0, slopes
  I rCert, rTube, sc[7];
  int kind;                        // 0: a sign condition excludes the solution, 3: it is its own mirror image
};
static I units(double x) {         // round(x 2^80)
  if (x == 0) return 0;
  int e;
  double m = frexp(x, &e);
  I k = (I)(long long)(m * 9007199254740992.0);
  int s = e + 27;
  if (s >= 0) return k * ((I)1 << s);
  if (-s > 120) return 0;
  return (k + ((I)1 << (-s - 1))) >> -s;
}
static double real(I a) { return ldexp((double)a, -80); }
static void witness(const Chart& C, const Z* w, Tile& T, bool sky) {
  double xc = real(T.box[0]), hx = real(T.box[1]), yc = real(T.box[2]), hy = real(T.box[3]);
  M7 Y0 = inverse(jacobian(C, w, xc, yc), sky);
  P3 x, y, z[7], f[7];
  memset(&x, 0, sizeof x), memset(&y, 0, sizeof y), memset(z, 0, sizeof z);
  x.a[0].r = xc, x.a[1].r = hx, y.a[0].r = yc, y.a[2].r = hy;
  for (int i = 0; i < 7; i++) z[i].a[0] = w[i];
  static const int lo[3] = {1, 3, 6}, hi[3] = {3, 6, 10};
  for (int d = 0; d < 3; d++) {
    values3(C, z, x, y, f);
    for (int m = lo[d]; m < hi[d]; m++) {
      Z s[7];
      times(&Y0.a[0][0], 7, 7, &f[0].a[m], 10, s, sky);
      for (int i = 0; i < 7; i++) z[i].a[m] = zsub(z[i].a[m], s[i]);
    }
  }
  for (int r = 0; r < 2; r++) {
    P3 s[7];
    values3(C, z, x, y, f);
    product(&Y0.a[0][0], 7, 7, &f[0].a[0], 10, &s[0].a[0], sky);
    for (int i = 0; i < 7; i++) for (int m = 0; m < 10; m++) z[i].a[m] = m ? zsub(z[i].a[m], s[i].a[m]) : w[i];
  }
  if (T.kind == 3) {                // make it equal to its mirror image
    P3 s[7];
    for (int i = 0; i < 7; i++) for (int m = 0; m < 10; m++) {
      Z a = z[i].a[m], b = z[SIG[i]].a[m];
      s[i].a[m] = {(a.r + b.r) / 2, (a.i - b.i) / 2};
    }
    memcpy(z, s, sizeof z);
  }
  const double h = 1e-6, q = 1.0 / (2 * h);
  M7 S[2];
  for (int k = 0; k < 2; k++) {
    M7 J[2];
    for (int s = 0; s < 2; s++) {
      double t = s ? -h : h, u = k ? 0.0 : t, v = k ? t : 0.0, uu = u * u, uv = u * v, vv = v * v;
      Z e[10] = {{1.0, 0}, {u, 0}, {v, 0}, {uu, 0}, {uv, 0}, {vv, 0}, {uu * u, 0}, {uu * v, 0}, {u * vv, 0}, {vv * v, 0}}, p[7];
      times(&z[0].a[0], 7, 10, e, 1, p, sky);
      J[s] = jacobian(C, p, xc + hx * u, yc + hy * v);
    }
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) {
      Z d = zsub(J[0].a[i][j], J[1].a[i][j]);
      S[k].a[i][j] = {d.r * q, d.i * q};
    }
    S[k] = product(product(Y0, S[k], sky), Y0, sky);
  }
  for (int i = 0; i < 7; i++) {
    for (int m = 0; m < 10; m++) T.z[i][m][0] = units(z[i].a[m].r), T.z[i][m][1] = units(z[i].a[m].i);
    for (int j = 0; j < 7; j++) {
      T.y[i][j][0][0] = units(Y0.a[i][j].r), T.y[i][j][0][1] = units(Y0.a[i][j].i);
      for (int k = 0; k < 2; k++) T.y[i][j][k + 1][0] = units(-S[k].a[i][j].r), T.y[i][j][k + 1][1] = units(-S[k].a[i][j].i);
    }
  }
}

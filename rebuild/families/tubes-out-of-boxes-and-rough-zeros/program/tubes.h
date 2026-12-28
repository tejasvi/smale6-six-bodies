// tubes.h : one tube from its box, its kind and a rough zero.  Everything after the search of the zero is exact integer
// arithmetic.
//
// THE EQUATIONS.  Eight unknowns: a, rho2, rho3 and five numbers of the kind; three real parameters: Re p, Im p, s (or
// X, Y, q for a slanted or bent box, see "direction").  The formulas stand below as text; a small reader turns them
// into the list of instructions (value, constant, +, -, *, minus, constant times, power) that the Lean files use, in
// the same order and with equal lines only once.
//
// THE TUBE.  (1) the zero at the centre of the box, rounded to 2^-64, and the inverse of the Jacobian, rounded to
// 2^-64; (2) the zero as a polynomial of degree 6 over the box and the inverse as one of degree 3, by Newton steps on
// polynomials whose coefficients are whole numbers over 2^64; (3) the sixteen radii: A = size of the residual, B = size
// of 1 - Y F' over the tube, the smallest r with A + B r < r, times a factor (9/8 or 33/32), plus 2; (4) eight
// rectangles that hold the tube over the whole box.
#pragma once
#include <quadmath.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using std::string;
using std::vector;
typedef __int128 I128;
typedef unsigned __int128 U128;
typedef int64_t L64;
typedef uint64_t M64;
#define FAIL(x) throw std::runtime_error(x)

// ---------------------------------------------------------------- the formulas as programs
struct Ins {
  char op;
  int a, b;
  long kr, ki;
};  // v a | c kr ki | a a b | s a b | m a b | n a | k a kr ki | p a b

struct Prog {
  vector<Ins> in;
  int out[8];
};

struct Val {
  bool num;
  long n;
  int r;
};  // a whole number or a register

struct Maker {
  Prog P;
  std::map<std::tuple<char, long, long, long>, int> ix;
  std::map<string, Val> var;
  const char* s;
  vector<int> R;

  Val let(char op, long a, long b, long c = 0) {
    auto k = std::make_tuple(op, a, b, c);
    auto it = ix.find(k);
    if (it != ix.end()) return {false, 0, it->second};
    int i = P.in.size();
    ix[k] = i;
    Ins t{op, 0, 0, 0, 0};
    if (op == 'c') {
      t.kr = a;
      t.ki = b;
    } else if (op == 'k') {
      t.a = a;
      t.kr = b;
      t.ki = c;
    } else {
      t.a = a;
      t.b = b;
    }
    P.in.push_back(t);
    return {false, 0, i};
  }

  int reg(const Val& v) { return v.num ? let('c', v.n, 0).r : v.r; }

  Val add(const Val& x, const Val& y) {
    if (x.num && y.num) return {true, x.n + y.n, 0};
    if (x.num) {
      int c = reg(x);
      return let('a', y.r, c);
    }
    int c = reg(y);
    return let('a', x.r, c);
  }

  Val sub(const Val& x, const Val& y) {
    if (x.num && y.num) return {true, x.n - y.n, 0};
    if (x.num) {
      int c = reg(x);
      return let('s', c, y.r);
    }
    int c = reg(y);
    return let('s', x.r, c);
  }

  Val mul(const Val& x, const Val& y) {
    if (x.num && y.num) return {true, x.n * y.n, 0};
    if (y.num) return let('k', x.r, y.n, 0);
    if (x.num) return let('k', y.r, x.n, 0);
    return let('m', std::min(x.r, y.r), std::max(x.r, y.r));
  }

  void sp() {
    while (*s == ' ' || *s == '\n') s++;
  }

  bool is(char c) {
    sp();
    if (*s == c && !(c == '*' && s[1] == '*')) {
      s++;
      return true;
    }
    return false;
  }

  Val atom() {
    sp();
    if (*s == '(') {
      s++;
      Val v = sum();
      if (!is(')')) FAIL("formula: ) expected");
      return v;
    }
    if (isdigit(*s)) {
      long n = strtol(s, (char**)&s, 10);
      return {true, n, 0};
    }
    string w;
    while (isalnum(*s) || *s == '_') w += *s++;
    if (w == "i") {
      if (!is('(')) FAIL("i(");
      Val v = sum();
      if (!is(')')) FAIL("i)");
      return let('k', v.r, 0, 1);
    }  // i(x) = the imaginary unit times x
    auto it = var.find(w);
    if (it == var.end()) FAIL("formula: unknown " + w);
    return it->second;
  }

  Val power() {
    Val v = atom();
    sp();
    if (s[0] == '^') {
      s++;
      sp();
      long n = strtol(s, (char**)&s, 10);
      return let('p', v.r, n);
    }
    return v;
  }

  Val prod() {
    Val v = power();
    while (is('*')) {
      Val w = power();
      v = mul(v, w);
    }
    return v;
  }

  Val sum() {
    Val v = prod();
    for (;;) {
      if (is('+')) {
        Val w = prod();
        v = add(v, w);
      } else if (is('-')) {
        Val w = prod();
        v = sub(v, w);
      } else return v;
    }
  }

  void run(const char* t) {  // name = formula;   > formula;  (a row of the system)
    s = t;
    for (;;) {
      sp();
      if (!*s) return;
      if (*s == '>') {
        s++;
        Val v = sum();
        R.push_back(v.r);
      } else {
        string w;
        while (isalnum(*s) || *s == '_') w += *s++;
        if (!is('=')) FAIL("formula: = expected after " + w);
        Val v = sum();
        var[w] = v;
      }
      if (!is(';')) FAIL(string("formula: ; expected at ") + string(s, strnlen(s, 40)));
    }
  }
};

// kinds: A, B, C (sign +-), D2 (sign +-), D1 (sign +-).  direction: empty = upright box, 4 numbers = straight, 9
// numbers = bent
inline Prog make_prog(const string& kind, int sg, const vector<long>& dir) {
  Maker G;
  auto v = [&](int i) { return G.let('v', i, 0); };
  G.var["g"] = {true, sg, 0};
  if (dir.empty()) {
    G.var["U"] = v(0);
    G.var["V"] = v(1);
    G.var["s"] = v(2);
  } else {
    G.var["X"] = v(0);
    G.var["Y"] = v(1);
    G.var["q"] = v(2);
    const char* n4[] = {"ta", "tb", "n1", "n2"};
    const char* n9[] = {"u1", "u2", "v1", "v2", "w1", "w2", "cA", "cB", "cC"};
    for (size_t i = 0; i < dir.size(); i++) G.var[dir.size() == 4 ? n4[i] : n9[i]] = {true, dir[i], 0};
    G.run("s = q * 64;");
    if (dir.size() == 4) G.run("U = X * ta - Y * tb + q * n1; V = X * tb + Y * ta + q * n2;");
    else {
      if (dir[6]) G.run("X = X + (Y * Y) * cA;");
      if (dir[7]) G.run("X = X + (Y * q) * cB;");
      if (dir[8]) G.run("X = X + (q * q) * cC;");
      G.run("U = X * u1 + Y * v1 + q * w1; V = X * u2 + Y * v2 + q * w2;");
    }
  }
  const char* nm[] = {"a", "r2", "r3", "x1", "x2", "x3", "x4", "x5"};
  for (int i = 0; i < 8; i++) G.var[nm[i]] = v(3 + i);
  G.run(
      "p = U + i(V); pb = U - i(V); it = i(s^3); cp = 1 + it; cm = 1 - it; p2 = p^2; pb2 = pb^2; L = 1 + p2; "
      "M = 1 - p2; Lb = 1 + pb2; Mb = 1 - pb2; L2 = L^2; M2 = M^2; a2 = a^2; Lb2 = Lb^2; Mb2 = Mb^2;"
      "L4 = L2^2; M4 = M2^2; a4 = a2^2; La = L * a; La2 = La^2; p3 = p2 * p; p6 = p3^2;"
      "> a * (cp * M - cm * (r2 * L)) + M * (cm * r3); "
      "> L2 + r2 * M2 + r3 * La2; "
      "> (Lb2 + r2 * Mb2) * (cm * Mb - cp * (r2 * Lb))^2 + r3^3 * (cp * (Mb * Lb))^2;");
  if (kind == "A")
    G.run(
        "E = x1; f = x2; D12 = x3; d13 = x4; D23 = x5; E2 = E^2; f2 = f^2; Mf2 = M2 * f2; e2 = p6 * E2;"
        "> L2 * (r3 * a2 + (p6 * p3) * (E2 * E)) + r2 * (Mf2 * f); "
        "> D12^2 * ((a2 - 1) * (e2 - a2)) - a2 * E2; "
        "> d13^2 * ((La2 - M2) * (Mf2 - La2)) - La2 * Mf2; "
        "> 4 * (D23^2 * (Mf2 - L2 * e2)) - L2 * (E2 * Mf2);"
        "> d13^3 * (E2 * (L4 * a4 - M2 * Mf2)) - D23^3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (D12^3 * (M2 * Mf2 * (e2 - a4)));");
  else if (kind == "B")
    G.run(
        "e = x1; F = x2; d12 = x3; D13 = x4; D23 = x5; e2 = e^2; F2 = F^2; MF2 = M2 * F2; Mf2 = p6 * MF2;"
        "> L2 * (r3 * a2 + e2 * e) + r2 * ((p6 * p3) * (MF2 * F)); "
        "> d12^2 * ((a2 - 1) * (e2 - a2)) - a2 * e2; "
        "> D13^2 * ((La2 - M2) * (Mf2 - La2)) - La2 * MF2; "
        "> 4 * (D23^2 * (Mf2 - L2 * e2)) - L2 * (e2 * MF2);"
        "> d12^3 * (M2 * MF2 * (e2 - a4)) - D23^3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (D13^3 * (e2 * (L4 * a4 - M2 * Mf2)));");
  else if (kind == "C")
    G.run(
        "h = x1; f = x2; D12 = x3; d13 = x4; D23 = x5; ph = p2 * h; e = a * g + ph; m = h * (a * (2 * g) + ph); "
        "e2 = e^2; f2 = f^2; Mf2 = M2 * f2;"
        "> L2 * (r3 * a2 + e2 * e) + r2 * (Mf2 * f); "
        "> D12^2 * ((a2 - 1) * m) - a2 * e2; "
        "> d13^2 * ((La2 - M2) * (Mf2 - La2)) - La2 * Mf2; "
        "> 4 * (D23^2 * (Mf2 - L2 * e2)) - L2 * (e2 * Mf2);"
        "> D12^3 * (M2 * Mf2 * (e2 - a4)) - D23^3 * (a4 * (L4 * e2 - M2 * Mf2)) + p3 * (d13^3 * (e2 * (L4 * a4 - M2 * Mf2)));");
  else if (kind == "D2")
    G.run(
        "e = x1; h = x2; d12 = x3; D13 = x4; D23 = x5; ph = p2 * h; F = La * g + ph; m = h * (La * (2 * g) + ph); "
        "e2 = e^2; F2 = F^2;"
        "> M * (L2 * (r3 * a2 + e2 * e)) + r2 * (F2 * F); "
        "> d12^2 * ((a2 - 1) * (e2 - a2)) - a2 * e2; "
        "> D13^2 * ((La2 - M2) * m) - La2 * F2; "
        "> 4 * (D23^2 * (F2 - L2 * e2)) - L2 * (e2 * F2);"
        "> D13^3 * (e2 * (L4 * a4 - M2 * F2)) - D23^3 * (a4 * (L4 * e2 - M2 * F2)) + p3 * (d12^3 * (M2 * F2 * (e2 - a4)));");
  else if (kind == "D1")
    G.run(
        "e = x1; h = x2; d12 = x3; d13 = x4; D23 = x5; ph = p2 * h; Le = L * e; F = Le * g + ph; "
        "m = h * (Le * (2 * g) + ph); e2 = e^2; F2 = F^2;"
        "> M * (L2 * (r3 * a2 + e2 * e)) + r2 * (F2 * F); "
        "> d12^2 * ((a2 - 1) * (e2 - a2)) - a2 * e2; "
        "> d13^2 * ((La2 - M2) * (F2 - La2)) - La2 * F2; "
        "> 4 * (D23^2 * m) - L2 * (e2 * F2);"
        "> p2^2 * (d13^3 * (e2 * (L4 * a4 - M2 * F2)) + d12^3 * (M2 * F2 * (e2 - a4))) - D23^3 * (a4 * (4 * (L2 * e2) - M2 * m));");
  else FAIL("unknown kind " + kind);
  if (G.R.size() != 8) FAIL("rows");
  for (int i = 0; i < 8; i++) G.P.out[i] = G.R[i];
  return G.P;
}

// ---------------------------------------------------------------- the zero: double, then 113 bits, then 226 bits where
// a rounding is close
typedef __float128 Q;

struct QQ {
  Q h, l;

  QQ(Q a = 0, Q b = 0) : h(a), l(b) {}

  QQ(double a) : h(a), l(0) {}

  QQ(long a) : h(a), l(0) {}
};

inline QQ two(Q a, Q b) {
  Q s = a + b, t = s - a;
  return QQ(s, (a - (s - t)) + (b - t));
}

inline QQ fast(Q a, Q b) {
  Q s = a + b;
  return QQ(s, b - (s - a));
}

inline QQ prd(Q a, Q b) {
  const Q c = (Q)((1ull << 57) + 1);
  Q p = a * b, t = c * a, x = t - (t - a), y = a - x, u = c * b, z = u - (u - b), w = b - z;
  return QQ(p, ((x * z - p) + x * w + y * z) + y * w);
}

inline QQ operator+(const QQ& a, const QQ& b) {
  QQ s = two(a.h, b.h), t = two(a.l, b.l);
  s.l += t.h;
  s = fast(s.h, s.l);
  s.l += t.l;
  return fast(s.h, s.l);
}

inline QQ operator-(const QQ& a) { return QQ(-a.h, -a.l); }

inline QQ operator-(const QQ& a, const QQ& b) { return a + (-b); }

inline QQ operator*(const QQ& a, const QQ& b) {
  QQ p = prd(a.h, b.h);
  p.l += a.h * b.l + a.l * b.h;
  return fast(p.h, p.l);
}

inline QQ operator/(const QQ& a, const QQ& b) {
  Q q = a.h / b.h;
  QQ r = a - b * QQ(q);
  Q t = r.h / b.h;
  r = r - b * QQ(t);
  Q u = r.h / b.h;
  QQ s = fast(q, t);
  return s + QQ(u);
}

inline double dbl(double x) { return x; }

inline double dbl(Q x) { return (double)x; }

inline double dbl(const QQ& x) { return (double)x.h; }

template <class F>
struct Cx {
  F r, i;
};

template <class F>
inline Cx<F> operator+(const Cx<F>& a, const Cx<F>& b) {
  return {a.r + b.r, a.i + b.i};
}

template <class F>
inline Cx<F> operator-(const Cx<F>& a, const Cx<F>& b) {
  return {a.r - b.r, a.i - b.i};
}

template <class F>
inline Cx<F> operator*(const Cx<F>& a, const Cx<F>& b) {
  return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r};
}

template <class F>
inline Cx<F> operator/(const Cx<F>& a, const Cx<F>& b) {
  F d = b.r * b.r + b.i * b.i;
  return {(a.r * b.r + a.i * b.i) / d, (a.i * b.r - a.r * b.i) / d};
}

template <class F>
inline Cx<F> mk(double a, double b = 0) {
  return {F(a), F(b)};
}

template <class F>
inline double ab(const Cx<F>& a) {
  return hypot(dbl(a.r), dbl(a.i));
}

template <class F>
inline Cx<F> scl(const Cx<F>& a, double k) {
  F f(k);
  return {a.r * f, a.i * f};
}

// values and, when G is given, derivatives by the eight unknowns
template <class F>
void eval(const Prog& P, const Cx<F>* E, vector<Cx<F>>& R, vector<Cx<F>>* G) {
  int n = P.in.size();
  R.resize(n);
  if (G) G->assign(n * 8, mk<F>(0));
  for (int i = 0; i < n; i++) {
    const Ins& t = P.in[i];
    Cx<F>* g = G ? &(*G)[8 * i] : nullptr;
    auto D = [&](int r) { return &(*G)[8 * r]; };
    switch (t.op) {
      case 'v':
        R[i] = E[t.a];
        if (g && t.a >= 3) g[t.a - 3] = mk<F>(1);
        break;
      case 'c': R[i] = mk<F>(t.kr, t.ki); break;
      case 'a':
        R[i] = R[t.a] + R[t.b];
        if (g)
          for (int j = 0; j < 8; j++) g[j] = D(t.a)[j] + D(t.b)[j];
        break;
      case 's':
        R[i] = R[t.a] - R[t.b];
        if (g)
          for (int j = 0; j < 8; j++) g[j] = D(t.a)[j] - D(t.b)[j];
        break;
      case 'm':
        R[i] = R[t.a] * R[t.b];
        if (g)
          for (int j = 0; j < 8; j++) g[j] = D(t.a)[j] * R[t.b] + R[t.a] * D(t.b)[j];
        break;
      case 'k': {
        Cx<F> x = R[t.a];
        if (t.ki == 0) {
          R[i] = scl(x, t.kr);
          if (g)
            for (int j = 0; j < 8; j++) g[j] = scl(D(t.a)[j], t.kr);
        } else {
          Cx<F> k = mk<F>(t.kr, t.ki);
          R[i] = x * k;
          if (g)
            for (int j = 0; j < 8; j++) g[j] = D(t.a)[j] * k;
        }
        break;
      }
      case 'p': {
        Cx<F> x = R[t.a], q = x;
        for (int j = 2; j < t.b; j++) q = q * x;
        R[i] = q * x;
        if (g) {
          q = scl(q, t.b);
          for (int j = 0; j < 8; j++) g[j] = q * D(t.a)[j];
        }
        break;
      }
      default: FAIL("instruction");
    }
  }
}

template <class F>
bool inverse(Cx<F> M[8][8], Cx<F> Y[8][8]) {
  for (int i = 0; i < 8; i++)
    for (int j = 0; j < 8; j++) Y[i][j] = mk<F>(i == j);
  for (int i = 0; i < 8; i++) {
    double m = 0;
    for (int j = 0; j < 8; j++) m = std::max(m, ab(M[i][j]));
    if (!(m > 0) || !std::isfinite(m)) return false;
    double s = exp2(-ilogb(m));
    for (int j = 0; j < 8; j++) M[i][j] = scl(M[i][j], s);
    Y[i][i] = mk<F>(s);
  }
  for (int c = 0; c < 8; c++) {
    int p = c;
    for (int i = c + 1; i < 8; i++)
      if (ab(M[i][c]) > ab(M[p][c])) p = i;
    if (!(ab(M[p][c]) > 0)) return false;
    if (p != c)
      for (int j = 0; j < 8; j++) {
        std::swap(M[p][j], M[c][j]);
        std::swap(Y[p][j], Y[c][j]);
      }
    Cx<F> d = mk<F>(1) / M[c][c];
    for (int j = 0; j < 8; j++) {
      M[c][j] = M[c][j] * d;
      Y[c][j] = Y[c][j] * d;
    }
    for (int i = 0; i < 8; i++)
      if (i != c) {
        Cx<F> f = M[i][c];
        if (dbl(f.r) == 0 && dbl(f.i) == 0) continue;
        for (int j = 0; j < 8; j++) {
          M[i][j] = M[i][j] - f * M[c][j];
          Y[i][j] = Y[i][j] - f * Y[c][j];
        }
      }
  }
  return true;
}

template <class F>
struct Num {
  static F par(I128 v);
  static bool rnd(const F& x, double tol, I128& r);
};

inline Q q128(I128 v) { return (Q)v; }

template <>
inline Q Num<Q>::par(I128 v) {
  return scalbnq((Q)v, -64);
}

template <>
inline bool Num<Q>::rnd(const Q& x, double tol, I128& r) {
  Q y = scalbnq(x, 64), z = rintq(y);
  r = (I128)z;
  return fabs((double)(y - z)) < .5 - tol;
}

template <>
inline QQ Num<QQ>::par(I128 v) {
  return QQ(scalbnq((Q)v, -64));
}

template <>
inline bool Num<QQ>::rnd(const QQ& x, double tol, I128& r) {
  Q h = scalbnq(x.h, 64), l = scalbnq(x.l, 64), z = rintq(h), d = (h - z) + l;
  if (d > (Q).5) {
    z += 1;
    d -= 1;
  } else if (d < -(Q).5) {
    z -= 1;
    d += 1;
  }
  r = (I128)z;
  return fabs((double)d) < .5 - tol;
}

// from doubles U: steps with the inverse Jacobian J1 in double, the rows in F, until the step no longer counts; then
// the inverse in F
template <class F>
bool refine(const Prog& P, const I128* pc, const Cx<double>* U, Cx<double> J1[8][8], double tol, I128* x0, I128* y0) {
  Cx<F> E[11];
  vector<Cx<F>> R, G;
  for (int i = 0; i < 3; i++) E[i] = {Num<F>::par(pc[i]), F(0.)};
  for (int j = 0; j < 8; j++) E[3 + j] = {F(U[j].r), F(U[j].i)};
  double last = 1e300;
  bool end = false;
  for (int k = 0; k < 24 && !end; k++) {
    eval(P, E, R, (vector<Cx<F>>*)nullptr);
    Cx<double> r[8];
    for (int i = 0; i < 8; i++) r[i] = {dbl(R[P.out[i]].r), dbl(R[P.out[i]].i)};
    double m = 0;
    for (int j = 0; j < 8; j++) {
      Cx<double> d{0, 0};
      for (int i = 0; i < 8; i++) d = d + J1[j][i] * r[i];
      m = std::max(m, ab(d) / (ab(U[j]) + 1e-3));
      E[3 + j] = {E[3 + j].r - F(d.r), E[3 + j].i - F(d.i)};
    }
    if (!(m < 1e300)) return false;
    if (m < 1e-36 || (k > 2 && m > last * .3)) end = true;
    if (k > 2 && m > 1e-24 && m > last) return false;
    last = m;
  }
  eval(P, E, R, &G);
  Cx<F> M[8][8], Y[8][8];
  for (int i = 0; i < 8; i++)
    for (int j = 0; j < 8; j++) M[i][j] = G[8 * P.out[i] + j];
  if (!inverse(M, Y)) return false;
  bool ok = true;
  for (int j = 0; j < 8; j++) {
    ok &= Num<F>::rnd(E[3 + j].r, tol, x0[2 * j]);
    ok &= Num<F>::rnd(E[3 + j].i, tol, x0[2 * j + 1]);
    for (int k = 0; k < 8; k++) {
      ok &= Num<F>::rnd(Y[j][k].r, tol, y0[2 * (8 * j + k)]);
      ok &= Num<F>::rnd(Y[j][k].i, tol, y0[2 * (8 * j + k) + 1]);
    }
  }
  return ok;
}

// Newton steps in double from U (sixteen numbers) at the centre pc; first = size of the first step against the zero, J1
// = inverse Jacobian there
inline bool steps(const Prog& P, const I128* pc, const double* U0, Cx<double>* Z, Cx<double> J1[8][8], double* first,
                  double* size = nullptr) {
  Cx<double> E[11];
  vector<Cx<double>> R, G;
  for (int i = 0; i < 3; i++) E[i] = {(double)pc[i] / 18446744073709551616., 0};
  for (int j = 0; j < 8; j++) E[3 + j] = {U0[2 * j], U0[2 * j + 1]};
  double last = 9;
  *first = 9;
  for (int k = 0; k < 40; k++) {
    eval(P, E, R, &G);
    Cx<double> M[8][8];
    double A[8][8];
    for (int i = 0; i < 8; i++)
      for (int j = 0; j < 8; j++) {
        M[i][j] = G[8 * P.out[i] + j];
        A[i][j] = ab(M[i][j]);
      }
    if (!inverse(M, J1)) return false;
    if (k && (last < 1e-12)) {
      if (size) {
        *size = 0;
        for (int a = 0; a < 8; a++) {
          double w[8];
          for (int c = 0; c < 8; c++) {
            w[c] = 0;
            for (int b = 0; b < 8; b++) w[c] += ab(J1[a][b]) * A[b][c];
          }
          for (int c = 0; c < 8; c++) {
            double s = 0;
            for (int b = 0; b < 8; b++) s += w[b] * ab(J1[b][c]);
            *size = std::max(*size, s);
          }
          double z = 0;
          for (int c = 0; c < 8; c++) z += w[c] * ab(E[3 + c]);
          *size = std::max(*size, z);
        }
      }
      break;
    }
    double m = 0;
    for (int j = 0; j < 8; j++) {
      Cx<double> d{0, 0};
      for (int i = 0; i < 8; i++) d = d + J1[j][i] * R[P.out[i]];
      E[3 + j] = E[3 + j] - d;
      m = std::max(m, ab(d) / (ab(E[3 + j]) + 1e-3));
    }
    if (!(m < 1e6)) return false;
    if (!k) *first = m;
    if (k > 8 && m < 1e-7 && m > last * .5) last = 0;
    else last = m;
  }
  for (int j = 0; j < 8; j++) Z[j] = E[3 + j];
  return last <= 1e-6;
}

// the zero near U and the inverse, rounded to 2^-64
inline bool zero(const Prog& P, const I128* pc, const double* U0, I128* x0, I128* y0, int* prec) {
  Cx<double> Z[8], J1[8][8];
  double f, size = 1e300;
  if (!steps(P, pc, U0, Z, J1, &f, &size)) return false;
  *prec = 1;
  // size = the largest entry of |Y| |M| |Y| and |Y| |M| |z| : times 2^-113 the error of the 113-bit numbers.  Below
  // 1e-7 of the last place they are used, and only where no rounding is closer than 1e-4
  if (ldexp(size, 64 - 113) < 1e-7 && refine<Q>(P, pc, Z, J1, 1e-4, x0, y0)) return true;
  *prec = 2;
  return refine<QQ>(P, pc, Z, J1, 1e-12, x0, y0);
}

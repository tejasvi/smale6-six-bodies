// write.h : a tube as Lean text.  The text itself stands in the forms (a file of templates); here only the numbers are
// put in.
#pragma once
#include "taylor.h"
#include <fstream>
#include <sstream>

inline string udec(U128 u) {
  if (!u) return "0";
  char b[48];
  int n = 48;
  while (u) {
    b[--n] = '0' + (int)(u % 10);
    u /= 10;
  }
  return string(b + n, 48 - n);
}

inline string sdec(I128 v) { return v < 0 ? "-" + udec(-(U128)v) : udec(v); }

inline string lit(I128 v) { return v < 0 ? "(-" + udec(-(U128)v) + ")" : udec(v); }  // a negative number in brackets

inline string pair2(const I128* v) { return "(" + lit(v[0]) + ", " + lit(v[1]) + ")"; }

template <class T, class F>
string list(const T* v, int n, F f) {
  string s = "[";
  for (int i = 0; i < n; i++) {
    if (i) s += ", ";
    s += f(v[i]);
  }
  return s + "]";
}

// the short form: all coefficients of a polynomial in one number, t bits each, in the order of the packed number of the
// Lean files
struct Pack {
  vector<int> ord;

  Pack(int D, int w2, int w3) {
    tm_init();
    vector<std::pair<int, int>> v;
    for (int i = 0; i < nm[D]; i++) v.push_back({T1[i][0] + w2 * T1[i][1] + w3 * T1[i][2], i});
    std::sort(v.begin(), v.end());
    for (auto& x : v) ord.push_back(x.second);
  }
};

inline bool fits(const Pack& P, const I128* c, int t, int sh) {
  I128 h = ((I128)1 << sh) >> 1, o = (I128)1 << (t - 1);
  for (int i : P.ord) {
    I128 x = ((c[i] + h) >> sh) + o;
    if (x < 0 || x >> t) return false;
  }
  return true;
}

inline string packed(const Pack& P, const I128* c, int t,
                     int sh) {  // hexadecimal, highest first, without leading zeros
  static const char* H = "0123456789abcdef";
  I128 h = ((I128)1 << sh) >> 1, o = (I128)1 << (t - 1);
  string s;
  for (int k = P.ord.size() - 1; k >= 0; k--) {
    I128 x = ((c[P.ord[k]] + h) >> sh) + o;
    for (int b = t - 4; b >= 0; b -= 4) s += H[(int)(x >> b) & 15];
  }
  size_t i = s.find_first_not_of('0');
  return "0x" + (i == string::npos ? string("0") : s.substr(i));
}

static const int NOROOM = 100;

struct Row {
  int k;
  string com, form, dirref;
  char sh;
  vector<long> dir;
  string kind;
  int sg;
  I128 pc[3], h[3];
  double U[16];
  int num, den;
};  // sh: 'o' long form, 's' short form, 'e' short form with a shift for every entry of the inverse

struct Done {
  std::map<string, string> val;
  string sh;
  U128 r[16];
  int prec;
};

inline Done make_tube(const Row& w, const Prog& P, Tube& T, const U128* want,
                      I128* x0) {  // want: the stored radii, to find out which factor (only when the table is made)
  static const Pack P6(6, 51, 71), P3(3, 19, 25);
  I128 y0[128];
  Done d;
  if (!zero(P, w.pc, w.U, x0, y0, &d.prec)) FAIL("the zero is not found from the rough one");
  T.use(P);
  T.newton(w.pc, w.h, x0, y0);
  bool ok = false;
  vector<std::pair<int, int>> F;
  if (want) F = {{9, 8}, {33, 32}, {2, 1}};
  else F = {{w.num, w.den}};
  for (auto& f : F) {
    ok = radii(T, f.first, f.second, d.r);
    if (ok && want) ok = !memcmp(d.r, want, sizeof d.r);
    if (ok) {
      const_cast<Row&>(w).num = f.first;
      const_cast<Row&>(w).den = f.second;
      break;
    }
  }
  if (!ok) FAIL("no radii");
  int sx = 0;
  if (w.sh != 'o') {
    for (;; sx++) {
      bool g = true;
      for (int j = 0; j < 8 && g; j++) g = fits(P6, T.X[j].r.c, 72, sx) && fits(P6, T.X[j].i.c, 72, sx);
      if (g) break;
      if (sx >= NOROOM) FAIL("packing");
    }
  }
  d.val["pc"] = list(w.pc, 3, lit);
  d.val["h"] = list(w.h, 3, lit);
  auto U = [](U128 v) { return udec(v); };
  d.val["rR"] = list(d.r, 8, U);
  d.val["rI"] = list(d.r + 8, 8, U);
  string s;
  if (w.sh == 'o') {
    s = "[";
    for (int j = 0; j < 8; j++) s += (j ? ", " : "") + pair2(x0 + 2 * j);
    d.val["x0"] = s + "]";
    s = "[";
    for (int a = 0; a < 8; a++) {
      s += a ? ", [" : "[";
      for (int b = 0; b < 8; b++) s += (b ? ", " : "") + pair2(y0 + 2 * (8 * a + b));
      s += "]";
    }
    d.val["y0"] = s + "]";
  } else {
    s = "[";
    for (int j = 0; j < 8; j++)
      s += string(j ? ", (" : "(") + packed(P6, T.X[j].r.c, 72, sx) + ", " + packed(P6, T.X[j].i.c, 72, sx) + ")";
    d.val["Xd"] = s + "]";
    int sy = 24;
    if (w.sh == 's')
      for (;; sy++) {
        bool g = true;
        for (int a = 0; a < 8 && g; a++)
          for (int b = 0; b < 8 && g; b++) g = fits(P3, T.Y[a][b].r.c, 48, sy) && fits(P3, T.Y[a][b].i.c, 48, sy);
        if (g) break;
        if (sy >= NOROOM) FAIL("packing");
      }
    s = "[";
    for (int a = 0; a < 8; a++) {
      s += a ? ", [" : "[";
      for (int b = 0; b < 8; b++) {
        const CP& y = T.Y[a][b];
        s += b ? ", (" : "(";
        int t = 48, q = sy;
        if (w.sh == 'e') {
          t = 32;
          q = 0;
          while (!fits(P3, y.r.c, t, q) || !fits(P3, y.i.c, t, q))
            if (++q >= NOROOM) FAIL("packing");
          s += std::to_string(q) + ", ";
        }
        s += packed(P3, y.r.c, t, q) + ", " + packed(P3, y.i.c, t, q) + ")";
      }
      s += "]";
    }
    d.val["Yd"] = s + "]";
    d.sh = w.sh == 's' ? std::to_string(sx) + " " + std::to_string(sy) : std::to_string(sx);
  }
  s = "[";
  for (int j = 0; j < 8; j++) {
    U128 q[2];
    for (int z = 0; z < 2; z++) {
      const I128* c = z ? T.X[j].i.c : T.X[j].r.c;
      I128 h = ((I128)1 << sx) >> 1;
      U128 v = 0;
      for (int i = 0; i < nm[6]; i++) {
        I128 x = ((c[i] + h) >> sx) << sx;
        if (!i) x -= x0[2 * j + z];
        v += AB(x);
      }
      q[z] = v + d.r[j + 8 * z] + 1;
    }
    s += string(j ? ", (" : "(") + lit(x0[2 * j]) + ", " + lit(x0[2 * j + 1]) + ", " + udec(q[0]) + ", " + udec(q[1]) +
         ")";
  }
  d.val["B"] = s + "]";
  return d;
}

inline void rep(string& s, const string& a, const string& b) {
  for (size_t i = 0; (i = s.find(a, i)) != string::npos; i += b.size()) s.replace(i, a.size(), b);
}

inline string tube_text(const Row& w, const Done& d,
                        const string& form) {  // form: the lines of a tube, r# = its name, long numbers left out
  string o = "/-! " + w.com + " -/\n", r = "r" + std::to_string(w.k);
  size_t i = 0;
  while (i <= form.size()) {
    size_t j = form.find('\n', i);
    if (j == string::npos) j = form.size();
    string l = form.substr(i, j - i);
    i = j + 1;
    if (l.find(" := ") == string::npos) {
      size_t q = l.find("def r#_");
      if (q == 0 || l.compare(0, 21, "noncomputable def r#_") == 0) {
        size_t e = l.find(' ', q + 7);
        l += " := " + d.val.at(l.substr(q + 7, e - q - 7));
      }
    }
    rep(l, "r#", r);
    rep(l, "@S", d.sh);
    if (!w.dirref.empty()) rep(l, "@DIR", w.dirref);
    if (l.find("@9") != string::npos) {
      string t;
      for (size_t k = 0; k < w.dir.size(); k++) t += (k ? ", " : "") + std::to_string(w.dir[k]);
      rep(l, "@9", t);
    }
    o += l + "\n";
  }
  return o;
}

inline string file_text(const string& mod, const string& head, const vector<string>& extra, const string& outer,
                        const vector<Row>& R, const vector<string>& T) {
  string o;
  bool im = false, ex = false;
  size_t i = 0;
  while (i < outer.size()) {
    size_t j = outer.find('\n', i);
    if (j == string::npos) j = outer.size();
    string l = outer.substr(i, j - i);
    i = j + 1;
    if (l.compare(0, 7, "import ") == 0) im = true;
    else if (im && !ex) {
      ex = true;
      for (auto& e : extra) o += "import " + e + "\n";
    }
    if (l == "/-! HEAD -/") {
      o += "/-! " + head + " -/\n";
      continue;
    }
    if (l == "end")
      for (auto& t : T) o += t;
    if (l.compare(0, 22, "#print axioms @MOD.r#_") == 0) {
      string n = l.substr(22, l.find(' ', 22) - 22);
      for (auto& r : R) o += "#print axioms " + mod + ".r" + std::to_string(r.k) + "_" + n + "\n";
      continue;
    }
    rep(l, "@MOD", mod);
    o += l + "\n";
  }
  return o;
}

// SHA-256
inline string sha256(const string& m) {
  static uint32_t K[64];
  static bool rdy = false;
  if (!rdy) {
    int n = 0;
    for (int p = 2; n < 64; p++) {
      bool q = true;
      for (int d = 2; d * d <= p; d++)
        if (p % d == 0) q = false;
      if (!q) continue;
      __float128 c = cbrtq((__float128)p);
      K[n++] = (uint32_t)(uint64_t)((c - floorq(c)) * 4294967296.);
    }
    rdy = true;
  }
  uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
  string s = m;
  s += (char)0x80;
  while (s.size() % 64 != 56) s += (char)0;
  for (int i = 7; i >= 0; i--) s += (char)(((uint64_t)m.size() * 8) >> (8 * i));
  auto R = [](uint32_t x, int n) { return (x >> n) | (x << (32 - n)); };
  for (size_t o = 0; o < s.size(); o += 64) {
    uint32_t w[64];
    const unsigned char* p = (const unsigned char*)s.data() + o;
    for (int i = 0; i < 16; i++) w[i] = p[4 * i] << 24 | p[4 * i + 1] << 16 | p[4 * i + 2] << 8 | p[4 * i + 3];
    for (int i = 16; i < 64; i++)
      w[i] = w[i - 16] + (R(w[i - 15], 7) ^ R(w[i - 15], 18) ^ (w[i - 15] >> 3)) + w[i - 7] +
             (R(w[i - 2], 17) ^ R(w[i - 2], 19) ^ (w[i - 2] >> 10));
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], k = h[7];
    for (int i = 0; i < 64; i++) {
      uint32_t t = k + (R(e, 6) ^ R(e, 11) ^ R(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i],
               u = (R(a, 2) ^ R(a, 13) ^ R(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
      k = g;
      g = f;
      f = e;
      e = d + t;
      d = c;
      c = b;
      b = a;
      a = t + u;
    }
    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
    h[5] += f;
    h[6] += g;
    h[7] += k;
  }
  char b[65];
  for (int i = 0; i < 8; i++) snprintf(b + 8 * i, 9, "%08x", h[i]);
  return string(b, 64);
}

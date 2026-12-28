// lean.h : a certificate as Lean text, out of its box, a rough zero and, rarely, a few corrections
#pragma once
#include "poly.h"
struct Hull { int o; i128 r, i; u128 a, b; };                                                            // value number o: centre (r, i), size of the rest (a, b)
struct Fix { bool y; int j, k, d; };                                                                     // digit k of number j of the solution (y: of the inverse) is d larger
#define NU_ 6
namespace one {
#include "certificate.inc"
}
#undef NU_
#define NU_ 11
namespace two {
#include "certificate.inc"
}
#undef NU_
static string udec(u128 u) { if (!u) return "0"; char b[48]; int n = 48; while (u) { b[--n] = '0' + (int)(u % 10); u /= 10; } return string(b + n, 48 - n); }
static string lit(i128 v) { return v < 0 ? "(-" + udec(ab(v)) + ")" : udec((u128)v); }
static i128 num(const string& s) { i128 v = 0; size_t i = !s.empty() && s[0] == '-'; if (i >= s.size()) FAIL("a number is missing"); for (; i < s.size(); i++) { if (s[i] < '0' || s[i] > '9') FAIL("number " + s.substr(0, 40)); v = v * 10 + (s[i] - '0'); } return s[0] == '-' ? -v : v; }
static vector<string> cut(const string& s, char c) { vector<string> v; size_t i = 0; for (;;) { size_t j = s.find(c, i); if (j == string::npos) { v.push_back(s.substr(i)); return v; } v.push_back(s.substr(i, j - i)); i = j + 1; } }
// one long number: digits of b bits with offset 2^(b-1), all monomials up to degree D
static string packed(const vector<i128>& c, int D, int b) {
  int n = nm(D); vector<u64> w((size_t)(((long)n * b) >> 6) + 4, 0); for (int i = 0; i < n; i++) { u128 v = (u128)((i < (int)c.size() ? c[i] : 0) + ((i128)1 << (b - 1))); long at = (long)i * b; size_t k = at >> 6; int s = at & 63; u128 g = s ? v >> (64 - s) : v >> 64; w[k] |= (u64)v << s; w[k + 1] |= (u64)g; w[k + 2] |= (u64)(g >> 64); }
  size_t m = w.size(); while (m && !w[m - 1]) m--; const u64 B = 1000000000000000000ull; vector<u64> d; while (m) { u64 r = 0; for (size_t i = m; i--;) { u128 x = (u128)r << 64 | w[i]; w[i] = (u64)(x / B); r = (u64)(x % B); } d.push_back(r); while (m && !w[m - 1]) m--; }
  if (d.empty()) return "0"; char q[32]; snprintf(q, 32, "%llu", (unsigned long long)d.back()); string s = q; for (size_t i = d.size() - 1; i--;) { snprintf(q, 32, "%018llu", (unsigned long long)d[i]); s += q; } return s; }
static int width(const vector<array<vector<i128>, 2>>& L) { u128 m = 0; for (auto& a : L) for (auto& p : a) for (i128 v : p) m = max(m, ab(v)); int n = 0; while (m) n++, m >>= 1; return n + 2; }
template <class C> static string text(const string& c, const string& key, int nu, const C& R, int SX, int SY) {
  size_t q = key.find('.'); if (q == string::npos) FAIL("kind " + key); string kind = "FAR.K" + key.substr(0, q) + ".", rows = key.substr(q + 1), z = nu == 11 ? "2" : "", ch = rows.substr(rows.size() - 1), cl = rows.substr(rows.size() - 2); bool pair = nu == 11; string chk = pair ? "checkPF" : key[1] == 'I' || key[1] == 'J' ? "FAR.checkCI" : "checkC0"; (void)z; string o; o.reserve(400000);
  auto list = [&](const char* n, const char* t, auto get, int m) { o += "def " + c + "_" + n + " : List " + t + " := ["; for (int i = 0; i < m; i++) o += (i ? ", " : "") + get(i); o += "]\n"; };
  list("pc", "Int", [&](int i) { return lit(R.pc[i]); }, 3); list("h", "Int", [&](int i) { return lit(R.h[i]); }, 3); list("rR", "Nat", [&](int i) { return udec(R.rad[i]); }, nu); list("rI", "Nat", [&](int i) { return udec(R.rad[nu + i]); }, nu);
  int bx = width(R.X), by = width(R.Y); o += "def " + c + "_Xn : List (Nat × Nat) := ["; for (int i = 0; i < nu; i++) o += (i ? ",\n (" : "(") + packed(R.X[i][0], 8, bx) + ", " + packed(R.X[i][1], 8, bx) + ")"; o += "]\n";
  o += "noncomputable def " + c + "_X : List MixTM5.CT := " + c + "_Xn.map (ctN (pos 160 8 92 118) " + std::to_string(bx) + " " + std::to_string(SX) + ")\n";
  o += "def " + c + "_Yn : List (List (Nat × Nat)) := ["; for (int i = 0; i < nu; i++) { o += i ? ",\n [" : "["; for (int j = 0; j < nu; j++) { auto& y = R.Y[i * nu + j]; o += (j ? ", (" : "(") + packed(y[0], 4, by) + ", " + packed(y[1], 4, by) + ")"; } o += "]"; } o += "]\n";
  o += "noncomputable def " + c + "_Y : List (List MixTM5.CT) := " + c + "_Yn.map fun row => row.map (ctN (pos 160 4 22 36) " + std::to_string(by) + " " + std::to_string(SY) + ")\n";
  auto hull = [&](const Hull& h) { return lit(h.r) + ", " + lit(h.i) + ", 64, " + udec(h.a) + ", " + udec(h.b) + ")"; }; o += "def " + c + "_HC : List HD45.PHD.HullDL := ["; for (size_t i = 0; i < R.H.size(); i++) o += (i ? ", (" : "(") + std::to_string(R.H[i].o) + ", " + hull(R.H[i]); o += "]\n";
  o += "def " + c + "_A2 : ℤ × ℤ × ℕ × ℕ × ℕ := (" + hull(R.A2) + "\n"; string p = pair ? "pp" : "p", oo = pair ? "oo" : "o", qq = pair ? "qq" : "q", ww = pair ? "ww" : "w";
  o += "theorem " + c + "_ok : " + chk + " K10 K5 K8 K4 K10_lok K5_lok " + kind + p + cl + " " + kind + oo + cl + " " + kind + qq + ch + " " + kind + ww + ch; for (const char* x : {"pc", "h", "rR", "rI", "X", "Y", "HC", "A2"}) o += " " + c + "_" + x; return o + " = true := by decide +kernel\n"; }
// parameters of a certificate:  number|kind.rows|SX|SY|zero[|corrections]     zero: 2 x 6 or 2 x 11 numbers, or = for the zero of the certificate before; corrections x3:17:-1 y70:3:1
struct Maker {
  std::map<string, Prog> M; one::VU y1; two::VU y2; int have = 0; explicit Maker(const string& f) : M(equations(f)) { init(); }
  template <int NU, class C, class VU, class F> string go(F f, const string& key, const i128* box, VU& y, const vector<string>& v, const string& c) {
    auto P = M.find(key); string q = key.substr(0, key.find('.')) + (NU == 11 ? ".qq" : ".q") + key.back(); auto Q = M.find(q); if (P == M.end() || Q == M.end()) FAIL("no equations " + key); if (v[4] == "=") { if (have != NU) FAIL("no certificate before this one"); } else { std::istringstream s(v[4]); for (auto& z : y) if (!(s >> z.r >> z.i)) FAIL("zero of " + c); }
    vector<Fix> fix; if (v.size() > 5 && !v[5].empty()) for (auto& w : cut(v[5], ' ')) { auto a = cut(w.substr(1), ':'); if (a.size() != 3) FAIL("corrections of " + c); fix.push_back({w[0] == 'y', (int)num(a[0]), (int)num(a[1]), (int)num(a[2])}); }
    C R; int sx = (int)num(v[2]), sy = (int)num(v[3]); if (!f(P->second, Q->second, NU == 11 ? 11 : (int)Q->second.o.size(), box, y, sx, sy, fix, R)) FAIL("no certificate " + c); y = R.y; have = NU; return text(c, key, NU, R, sx, sy); }
  string certificate(const string& par, const i128* box) { auto v = cut(par, '|'); if (v.size() < 5) FAIL("parameters"); string c = "c" + v[0]; bool pair = v[1].find(".pp") != string::npos; return pair ? go<11, two::Cert>(two::certificate, v[1], box, y2, v, c) : go<6, one::Cert>(one::certificate, v[1], box, y1, v, c); }
};
// the six numbers of a line  -- NAME box ..
static bool box_of(const string& l, i128* b) { size_t i = l.rfind(" box "); if (l.compare(0, 3, "-- ") || i == string::npos) return false; auto v = cut(l.substr(i + 5), ' '); if (v.size() != 6) return false; for (int k = 0; k < 6; k++) b[k] = num(v[k]); return true; }

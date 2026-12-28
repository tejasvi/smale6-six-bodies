// texts.h : a text out of its reduced form.  Where the numbers of a record were taken out, the text has \x01 .. \x02 :
//   \x01X|equations|bits of a digit of the inverse|low bits left out|factor of the radii|zero\x02   the centre; zero: 36 rough numbers, or = for the zero of the record before
//   \x01Y\x02 \x01R\x02 \x01I\x02 \x01B\x02 \x01T\x02                                               inverse, radii (real, imaginary parts), rectangles, digits of the centre of the same record
// The box stands above in the lines <record>_pc and <record>_h.
#pragma once
#include "record.h"
inline vector<string> cut(const string& s, char c) { vector<string> v; size_t i = 0; for (;;) { size_t j = s.find(c, i); if (j == string::npos) { v.push_back(s.substr(i)); return v; } v.push_back(s.substr(i, j - i)); i = j + 1; } }
inline void three(const string& o, const char* what, I128* v) { size_t i = o.rfind(what); if (i == string::npos) FAIL("no box above a record"); i += strlen(what); size_t j = o.find(']', i); if (j == string::npos) FAIL("form of a box"); string s; for (char c : o.substr(i, j - i)) if (c != '(' && c != ')' && c != ' ') s += c; auto w = cut(s, ','); if (w.size() != 3) FAIL("form of a box"); for (int k = 0; k < 3; k++) v[k] = num(w[k]); }
struct Writer {
  std::map<string, Prog> M; std::unique_ptr<Tube> T; double U[N2]; bool have = false; Rec R; explicit Writer(const string& eq) : M(equations(eq)), T(new Tube) {}
  const string& piece(const string& p, const string& o) {
    if (p[0] == 'X') { auto v = cut(p, '|'); if (v.size() != 6) FAIL("form of a record"); auto e = M.find(v[1]); if (e == M.end()) FAIL("no equations " + v[1]); three(o, "_pc : List ℤ := [", R.pc); three(o, "_h : List ℤ := [", R.h); auto f = cut(v[4], '/'); if (f.size() != 2) FAIL("form of a record");
      if (v[5] == "=") { if (!have) FAIL("no record before this one"); } else { std::istringstream s(v[5]); for (double& x : U) if (!(s >> x)) FAIL("form of a zero"); }
      int prec; have = false; record(e->second, *T, U, (int)num(v[2]), (int)num(v[3]), (int)num(f[0]), (int)num(f[1]), R, &prec); for (int i = 0; i < N2; i++) U[i] = ldexp((double)R.x0[i], -64); have = true; return R.Xd; }
    if (p.size() != 1 || !have) FAIL("form of a record"); switch (p[0]) { case 'Y': return R.Yd; case 'R': return R.rR; case 'I': return R.rI; case 'B': return R.B; case 'T': return R.T; default: FAIL("form of a record"); } }
  string whole(const string& b) { have = false; string o; o.reserve(b.size() + 1000000); size_t i = 0; for (;;) { size_t p = b.find('\x01', i); if (p == string::npos) { o.append(b, i, string::npos); return o; } o.append(b, i, p - i); size_t q = b.find('\x02', p); if (q == string::npos) FAIL("form of the block"); o += piece(b.substr(p + 1, q - p - 1), o); i = q + 1; } }
};

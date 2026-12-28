// record.h : the numbers of one record as text: centre, inverse, radii, rectangles, digits
#pragma once
#include "taylor.h"
#include <fstream>
#include <memory>
#include <sstream>
inline string udec(U128 u) { if (!u) return "0"; char b[48]; int n = 48; while (u) { b[--n] = '0' + (int)(u % 10); u /= 10; } return string(b + n, 48 - n); }
inline string lit(I128 v) { return v < 0 ? "(-" + udec(-(U128)v) + ")" : udec(v); }
inline I128 num(const string& s) { I128 v = 0; size_t i = !s.empty() && s[0] == '-'; if (i >= s.size()) FAIL("a number is missing"); for (; i < s.size(); i++) { if (s[i] < '0' || s[i] > '9') FAIL("number " + s.substr(0, 40)); v = v * 10 + (s[i] - '0'); } return s[0] == '-' ? -v : v; }
// all coefficients of a polynomial in one number, t bits each, in the order of the packed numbers of the library
struct Pack { vector<int> ord; Pack(int D, int w2, int w3) { tm_init(); vector<std::pair<int, int>> v; for (int i = 0; i < nm[D]; i++) v.push_back({T1[i][0] + w2 * T1[i][1] + w3 * T1[i][2], i}); std::sort(v.begin(), v.end()); for (auto& x : v) ord.push_back(x.second); } };
inline string hexa(const vector<U128>& d, int t) { static const char* H = "0123456789abcdef"; string s; for (size_t k = d.size(); k-- > 0;) for (int b = t - 4; b >= 0; b -= 4) s += H[(int)(d[k] >> b) & 15]; size_t i = s.find_first_not_of('0'); return "0x" + (i == string::npos ? string("0") : s.substr(i)); }
inline string packed(const Pack& P, const I128* c, int t, int sh) { I128 h = ((I128)1 << sh) >> 1, o = (I128)1 << (t - 1); vector<U128> d; for (int i : P.ord) { I128 x = ((c[i] + h) >> sh) + o; if (x < 0 || (t < 127 && x >> t)) FAIL("a digit is too large"); d.push_back((U128)x); } return hexa(d, t); }
struct Rec { I128 pc[3], h[3], x0[N2]; U128 r[N2]; string Xd, Yd, rR, rI, B, T; };
inline const Pack& P6() { static const Pack P(6, 51, 71); return P; }
inline const Pack& P3() { static const Pack P(3, 19, 25); return P; }
// U: rough zero; t, sy: bits of a digit of the inverse and low bits left out
inline void record(const Prog& P, Tube& T, const double* U, int t, int sy, int numr, int den, Rec& R, int* prec) {
  static I128 y0[2 * NU * NU]; if (!zero(P, R.pc, U, R.x0, y0, prec)) FAIL("the zero is not found from the rough one"); T.use(P); T.newton(R.pc, R.h, R.x0, y0); if (!radii(T, numr, den, R.r)) FAIL("no radii");
  R.Xd = "["; for (int j = 0; j < NU; j++) R.Xd += string(j ? ", (" : "(") + packed(P6(), T.X[j].r.c, 72, 0) + ", " + packed(P6(), T.X[j].i.c, 72, 0) + ")"; R.Xd += "]";
  R.Yd = "["; for (int a = 0; a < NU; a++) { R.Yd += a ? ", [" : "["; for (int b = 0; b < NU; b++) R.Yd += string(b ? ", (" : "(") + packed(P3(), T.Y[a][b].r.c, t, sy) + ", " + packed(P3(), T.Y[a][b].i.c, t, sy) + ")"; R.Yd += "]"; } R.Yd += "]";
  R.rR = "["; R.rI = "["; for (int j = 0; j < NU; j++) { R.rR += (j ? ", " : "") + udec(R.r[j]); R.rI += (j ? ", " : "") + udec(R.r[j + NU]); } R.rR += "]"; R.rI += "]";
  R.B = "["; for (int j = 0; j < NU; j++) { U128 q[2]; for (int z = 0; z < 2; z++) { const I128* c = z ? T.X[j].i.c : T.X[j].r.c; U128 v = 0; for (int i = 0; i < nm[6]; i++) v += AB(i ? c[i] : c[i] - R.x0[2 * j + z]); q[z] = v + R.r[j + NU * z] + 1; } R.B += string(j ? ", (" : "(") + lit(R.x0[2 * j]) + ", " + lit(R.x0[2 * j + 1]) + ", " + udec(q[0]) + ", " + udec(q[1]) + ")"; } R.B += "]";
  auto dig = [&](const I128* c) { vector<U128> d; for (int i = 0; i < nm[6]; i++) d.push_back(2 * AB(c[i]) + (c[i] < 0)); return hexa(d, 72); };
  R.T = "["; for (int j = 0; j < NU; j++) R.T += string(j ? ", (" : "(") + dig(T.X[j].r.c) + ", " + dig(T.X[j].i.c) + ")"; R.T += "]";
}
inline std::map<string, Prog> equations(const string& f) {
  std::ifstream h(f); if (!h) FAIL("no file " + f); std::map<string, Prog> M; string l; while (getline(h, l)) { size_t a = l.find('\t'), b = l.find('\t', a + 1); if (a == string::npos || b == string::npos) FAIL("form of " + f); Prog& e = M[l.substr(0, a)]; std::istringstream s(l.substr(a + 1, b - a - 1)); string w;
    while (s >> w) { Ins x{w[0], 0, 0, 0, 0}; long p = 0, q = 0, r = 0; if (sscanf(w.c_str() + 1, "%ld,%ld,%ld", &p, &q, &r) < 1) FAIL("form of " + f); if (x.op == 'c') { x.kr = p; x.ki = q; } else if (x.op == 'k') { x.a = p; x.kr = q; x.ki = r; } else { x.a = p; x.b = q; } e.in.push_back(x); } std::istringstream t(l.substr(b + 1)); int o, n = 0; while (t >> o) { if (n >= NU) FAIL("rows"); e.out[n++] = o; } if (n != NU) FAIL("rows"); } return M; }

// lists.h : the long lists of a certificate as Lean text:  ((SWXC.V2.cX 6 SWXC.V2.pl8 [widths] number), (SWXC.V2.cY 6 SWXC.V2.pl4 [(t, [widths], number), ..]))
// They follow from the box, the zero and the inverse of the Jacobian at its centre: the inverse was taken in double and rounded to 20 binary digits; an entry that is zero in truth then carries a small
// whole number (noise of the last place).  This noise, and nothing else, has to be stored.
#pragma once
#include "lists6.h"
#include <sstream>
#include <unordered_map>
inline string udec(U128 u) { if (!u) return "0"; char b[48]; int n = 48; while (u) { b[--n] = '0' + (int)(u % 10); u /= 10; } return string(b + n, 48 - n); }
inline string sdec(I128 v) { return v < 0 ? "-" + udec(-(U128)v) : udec(v); }
inline I128 num(const string& s) { I128 v = 0; size_t i = !s.empty() && s[0] == '-'; for (; i < s.size(); i++) { if (s[i] < '0' || s[i] > '9') FAIL("number " + s.substr(0, 40)); v = v * 10 + (s[i] - '0'); } return i && s[0] == '-' ? -v : v; }
inline vector<I128> numbers(const string& s) { vector<I128> v; size_t i = 0; while (i < s.size()) { if (s[i] == '-' || isdigit((unsigned char)s[i])) { size_t j = i + 1; while (j < s.size() && isdigit((unsigned char)s[j])) j++; v.push_back(num(s.substr(i, j - i))); i = j; } else i++; } return v; }
struct Big { vector<M64> w; void put(U128 v, long at) { size_t k = at >> 6; int s = at & 63; if (w.size() < k + 4) w.resize(k + 4, 0); w[k] |= (M64)v << s; U128 g = s ? v >> (64 - s) : v >> 64; w[k + 1] |= (M64)g; w[k + 2] |= (M64)(g >> 64); }
  U128 get(long at, int n) const { size_t k = at >> 6; int s = at & 63; auto q = [&](size_t i) { return i < w.size() ? w[i] : 0; }; U128 v = (U128)q(k) >> s | (U128)q(k + 1) << (64 - s); if (s && n > 128 - s) v |= (U128)q(k + 2) << (128 - s); if (!s) v = (U128)q(k + 1) << 64 | q(k); return n >= 128 ? v : v & (((U128)1 << n) - 1); }
  string dec() { vector<M64> d, a = w; size_t n = a.size(); while (n && !a[n - 1]) n--; const M64 B = 1000000000000000000ull; while (n) { M64 r = 0; for (size_t i = n; i--;) { U128 x = (U128)r << 64 | a[i]; a[i] = (M64)(x / B); r = (M64)(x % B); } d.push_back(r); while (n && !a[n - 1]) n--; }
    if (d.empty()) return "0"; char b[32]; snprintf(b, 32, "%llu", (unsigned long long)d.back()); string s = b; for (size_t i = d.size() - 1; i--;) { snprintf(b, 32, "%018llu", (unsigned long long)d[i]); s += b; } return s; }
  static Big of(const char* s, size_t n) { Big x; size_t i = 0; while (i < n) { size_t k = std::min<size_t>(n - i, i ? 18 : ((n - 1) % 18) + 1); M64 v = 0, m = 1; for (size_t j = 0; j < k; j++) { v = v * 10 + (s[i + j] - '0'); m *= 10; } i += k; M64 c = v; for (auto& q : x.w) { U128 t = (U128)q * m + c; q = (M64)t; c = (M64)(t >> 64); } if (c) x.w.push_back(c); } return x; } };
inline int bits(U128 v) { int n = 0; while (v) { n++; v >>= 1; } return n; }
// digits of twelve polynomials with one width for every degree; the widths as [68, 61, ..] or, il, as (il% "68 61 ..")
inline void pack12(int D, const I128* const* c, int t, const char* gap, std::ostringstream& o, bool il) {
  int w[10], n = nm[D]; for (int d = 0; d <= D; d++) { U128 m = 1; for (int j = 0; j < 12; j++) for (int k = d ? nm[d - 1] : 0; k < nm[d]; k++) { I128 a = t ? (c[j][k] + (((I128)1 << t) >> 1)) >> t : c[j][k]; m = std::max(m, AB(a)); } w[d] = bits(m) + 1; }
  Big x; long at = 0; for (int j = 0; j < 12; j++) for (int k = 0; k < n; k++) { int q = w[dg[k]]; I128 a = t ? (c[j][k] + (((I128)1 << t) >> 1)) >> t : c[j][k]; x.put((U128)(a + ((I128)1 << (q - 1))), at); at += q; }
  o << (il ? "(il% \"" : "["); for (int d = 0; d <= D; d++) o << (d ? il ? " " : ", " : "") << w[d]; o << (il ? "\")" : "]") << gap << x.dec();
}
struct Seed { string sys; I128 x0[12], y0[72]; };
struct List { string sfx; int t[6]; bool il = false; };
inline string list_text(const six::Series& S, const List& L) {
  std::ostringstream o; const I128* c[12]; for (int a = 0; a < 6; a++) { c[2 * a] = S.X[a].r.c; c[2 * a + 1] = S.X[a].i.c; } o << "((SWXC.V2.cX 6 SWXC.V2.pl8" << L.sfx << " "; pack12(8, c, 0, " ", o, L.il); o << "), (SWXC.V2.cY 6 SWXC.V2.pl4" << L.sfx << " [";
  for (int r = 0; r < 6; r++) { for (int a = 0; a < 6; a++) { c[2 * a] = S.Y[r][a].r.c; c[2 * a + 1] = S.Y[r][a].i.c; } o << (r ? ", (" : "(") << L.t[r] << ", "; pack12(4, c, L.t[r], ", ", o, L.il); o << ")"; } o << "]))"; return o.str();
}
// the bits that are left out of a row of the inverse: by the radii, m = 36 or 44, 0 = none
inline void rows_cut(int m, const I128* rad, int* t) { I128 mx = 0; for (int i = 0; i < 6; i++) mx = std::max(mx, rad[i]); for (int i = 0; i < 6; i++) t[i] = m ? std::max(0, 64 - m - bits((U128)(mx / std::max<I128>(1, rad[i])))) : 0; }
inline I128 round20(I128 v) { int n = bits(AB(v)); if (n <= 20) return v; int s = n - 20; I128 a = AB(v), h = (I128)1 << (s - 1), q = a >> s, r = a - (q << s); if (r > h || (r == h && (q & 1))) q++; a = q << s; return v < 0 ? -a : a; }
inline I128 nearest_double(I128 v) { return (I128)(double)v; }
// zero and inverse in the maker's form, but for the noise
inline bool seed(const six::Eq& E, const I128* pc, const double* U, Seed& s) { I128 x[12], y[72]; if (!six::zero(E, pc, U, x, y)) return false; for (int i = 0; i < 12; i++) s.x0[i] = nearest_double(x[i]); for (int i = 0; i < 72; i++) s.y0[i] = round20(y[i]); return true; }
static double as_double(I128 x) { return (double)x / 18446744073709551616.; }

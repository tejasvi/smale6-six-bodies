// text.hpp : big numbers written in digits, and the forms in which a text stores the lists of a certificate
#pragma once
#include "core.hpp"
#include <algorithm>
struct Big { vector<u64> w; void bits(size_t at, u128 v, int n) { size_t k = at >> 6; int s = at & 63; if (w.size() < k + 4) w.resize(k + 4, 0); u64 a = (u64)v, b = (u64)(v >> 64); w[k] |= a << s; if (s) { w[k + 1] |= a >> (64 - s) | b << s; w[k + 2] |= b >> (64 - s); } else w[k + 1] |= b; (void)n; }
    u128 get(size_t at, int n) const { size_t k = at >> 6; int s = at & 63; auto g = [&](size_t i) { return i < w.size() ? w[i] : 0; }; u64 a = g(k) >> s, b = g(k + 1) >> s; if (s) { a |= g(k + 1) << (64 - s); b |= g(k + 2) << (64 - s); } u128 v = (u128)b << 64 | a; return n >= 128 ? v : v & (((u128)1 << n) - 1); } };
static const u64 E19 = 10000000000000000000ULL;
static inline u64 div2(u64 hi, u64 lo, u64& rem) {
#if defined(__x86_64__)
    u64 q; __asm__("divq %4" : "=a"(q), "=d"(rem) : "a"(lo), "d"(hi), "rm"(E19) : "cc"); return q;
#else
    u128 v = (u128)hi << 64 | lo; rem = (u64)(v % E19); return (u64)(v / E19);
#endif
}
static void put_dec(string& o, const Big& b) { vector<u64> v = b.w; while (!v.empty() && !v.back()) v.pop_back(); if (v.empty()) { o += '0'; return; } vector<u64> d; while (!v.empty()) { u64 r = 0; for (size_t i = v.size(); i-- > 0;) v[i] = div2(r, v[i], r); d.push_back(r); while (!v.empty() && !v.back()) v.pop_back(); }
    char t[24]; snprintf(t, 24, "%llu", (unsigned long long)d.back()); o += t; for (size_t i = d.size() - 1; i-- > 0;) { char q[20]; u64 x = d[i]; for (int k = 18; k >= 0; k--) { q[k] = '0' + x % 10; x /= 10; } o.append(q, 19); } }
static void put_u(string& o, u128 v) { char t[48]; int n = 48; if (!v) { o += '0'; return; } while (v) { t[--n] = '0' + (int)(v % 10); v /= 10; } o.append(t + n, 48 - n); }
static void put_i(string& o, long v) { char t[24]; snprintf(t, 24, "%ld", v); o += t; }
static bool dec(const char*& p, const char* e, Big& b) { b.w.clear(); const char* s = p; while (p < e && *p >= '0' && *p <= '9') p++; if (p == s) return false; size_t n = p - s, i = 0; vector<u64>& w = b.w; w.reserve(n / 19 + 4); size_t f = n % 19 ? n % 19 : 19;
    while (i < n) { u64 x = 0, m = 1; for (size_t k = 0; k < f; k++) { x = x * 10 + (s[i++] - '0'); m *= 10; } u64 c = x; for (auto& y : w) { u128 t = (u128)y * m + c; y = (u64)t; c = (u64)(t >> 64); } if (c) w.push_back(c); f = 19; } return true; }
static bool eat(const char*& p, const char* e, const char* w) { size_t n = strlen(w); if ((size_t)(e - p) < n || memcmp(p, w, n)) return false; p += n; return true; }
static bool num(const char*& p, const char* e, u128& v) { const char* s = p; v = 0; while (p < e && *p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0'); return p > s; }
static bool snum(const char*& p, const char* e, i128& v) { bool m = p < e && *p == '-'; if (m) p++; u128 u; if (!num(p, e, u)) return false; v = m ? -(i128)u : (i128)u; return true; }
static int blen(u128 v) { int n = 0; while (v) { n++; v >>= 1; } return n; }
struct Poly { vector<i128> c; u128 bd = 0; };                           // all coefficients in the order of the text
static vector<i128> coefs(const P& x, int D) { vector<i128> v(NMON[D]); for (int k = 0; k < NMON[D]; k++) v[k] = at(x, k); return v; }
static u128 mag(i128 a) { return a < 0 ? -(u128)a : (u128)a; }
// ---- form 1: [(SWXC.px b SWXC.pl8 number 0 bound, ..), ..], one width b for the list
static void put1(string& o, const vector<vector<i128>>& c, const vector<u128>& bd, int D, bool a, int width = 0) { u128 m = 1; for (auto& q : c) for (auto x : q) m = std::max(m, mag(x)); int b = std::max(width, blen(m) + 2); o += '['; size_t n = c.size();
    for (size_t k = 0; k < n; k++) { o += k % 2 ? ", " : (k ? "), (" : "("); o += "SWXC.px "; put_i(o, b); o += D == 8 ? " SWXC.pl8" : " SWXC.pl4"; if (a) o += 'a'; o += ' '; Big g; for (size_t i = 0; i < c[k].size(); i++) g.bits(b * i, (u128)(c[k][i] + ((i128)1 << (b - 1))), b); put_dec(o, g); o += " 0 "; put_u(o, bd[k]); } o += ")]"; }
static u128 most(const vector<i128>& q) { u128 m = 1; for (auto x : q) m = std::max(m, mag(x)); return m; }
static bool CANON = true;                                             // set to false by a reader when a number was not written in the shortest way
static bool above(const Big& g, size_t bits) { for (size_t i = bits >> 6; i < g.w.size(); i++) { u64 v = g.w[i]; if (i == bits >> 6 && (bits & 63)) v >>= bits & 63; if (v) return true; } return false; }
static bool get1(const char*& p, const char* e, vector<vector<i128>>& c, vector<u128>& bd, int& D, bool& a, size_t n, int* width = nullptr) { c.clear(); bd.clear(); D = 0; if (!eat(p, e, "[")) return false; for (size_t k = 0; k < n; k++) { if (!eat(p, e, k % 2 ? ", " : (k ? "), (" : "("))) return false; u128 b, x; if (!eat(p, e, "SWXC.px ") || !num(p, e, b) || b > 126 || b < 3) return false;
        if (width) *width = (int)b; int d = eat(p, e, " SWXC.pl8") ? 8 : eat(p, e, " SWXC.pl4") ? 4 : 0; if (!d || (D && d != D)) return false; D = d; a = eat(p, e, "a"); Big g; if (!eat(p, e, " ") || !dec(p, e, g) || !eat(p, e, " 0 ") || !num(p, e, x)) return false; vector<i128> q(NMON[d]); for (int i = 0; i < NMON[d]; i++) q[i] = (i128)g.get((size_t)b * i, (int)b) - ((i128)1 << ((int)b - 1)); if (above(g, (size_t)b * NMON[d])) CANON = false; c.push_back(q); bd.push_back(x); } return eat(p, e, ")]"); }
// ---- form 2: widths by degree and one number for several polynomials
static void put_w(string& o, const vector<int>& w, bool il) { o += il ? "(il% \"" : "["; for (size_t i = 0; i < w.size(); i++) { if (i) o += il ? " " : ", "; put_i(o, w[i]); } o += il ? "\")" : "]"; }
static bool get_w(const char*& p, const char* e, vector<int>& w, bool& il) { w.clear(); il = eat(p, e, "(il% \""); if (!il && !eat(p, e, "[")) return false; for (;;) { u128 v; if (!num(p, e, v)) return false; w.push_back((int)v); if (il) { if (eat(p, e, "\")")) return true; if (!eat(p, e, " ")) return false; } else { if (eat(p, e, "]")) return true; if (!eat(p, e, ", ")) return false; } } }
static void pack2(string& o, const vector<vector<i128>>& c, int D, bool il) { vector<int> w(D + 1); vector<u128> m(D + 1, 1); for (auto& q : c) for (size_t i = 0; i < q.size(); i++) m[MDEG[i]] = std::max(m[MDEG[i]], mag(q[i])); for (int d = 0; d <= D; d++) w[d] = blen(m[d]) + 1; put_w(o, w, il); o += ' '; Big g; size_t at = 0; for (auto& q : c) for (size_t i = 0; i < q.size(); i++) { int k = w[MDEG[i]]; g.bits(at, (u128)(q[i] + ((i128)1 << (k - 1))), k); at += k; } put_dec(o, g); }
static bool unpack2(const char*& p, const char* e, vector<vector<i128>>& c, int D, int n, bool& il, const char* mid) { vector<int> w; if (!get_w(p, e, w, il) || (int)w.size() != D + 1 || !eat(p, e, mid)) return false; Big g; if (!dec(p, e, g)) return false; c.assign(n, vector<i128>(NMON[D])); size_t at = 0; for (auto& q : c) for (int i = 0; i < NMON[D]; i++) { int k = w[MDEG[i]]; if (k < 1 || k > 126) return false; q[i] = (i128)g.get(at, k) - ((i128)1 << (k - 1)); at += k; } if (above(g, at)) CANON = false; for (int d = 0; d <= D; d++) { u128 m = 1; for (auto& q : c) for (int i = 0; i < NMON[D]; i++) if (MDEG[i] == d) m = std::max(m, mag(q[i])); if (w[d] != blen(m) + 1) CANON = false; } return true; }
struct V2 { vector<vector<i128>> X; int t[6]; vector<vector<i128>> Y[6]; bool a = false, il = false; };
static void putX(string& o, const V2& v) { o += "(SWXC.V2.cX 6 SWXC.V2.pl8"; if (v.a) o += 'a'; o += ' '; pack2(o, v.X, 8, v.il); o += ')'; }
static void putY(string& o, const V2& v) { o += "(SWXC.V2.cY 6 SWXC.V2.pl4"; if (v.a) o += 'a'; o += " ["; for (int k = 0; k < 6; k++) { o += k ? ", (" : "("; put_i(o, v.t[k]); o += ", "; string s; vector<vector<i128>> const& c = v.Y[k]; string r; pack2(r, c, 4, v.il); size_t q = r.rfind(' '); o.append(r, 0, q); o += ", "; o.append(r, q + 1, string::npos); o += ')'; } o += "])"; }
static bool getX(const char*& p, const char* e, V2& v) { if (!eat(p, e, "(SWXC.V2.cX 6 SWXC.V2.pl8")) return false; v.a = eat(p, e, "a"); return eat(p, e, " ") && unpack2(p, e, v.X, 8, 12, v.il, " ") && eat(p, e, ")"); }
static bool getY(const char*& p, const char* e, V2& v) { if (!eat(p, e, "(SWXC.V2.cY 6 SWXC.V2.pl4")) return false; v.a = eat(p, e, "a"); if (!eat(p, e, " [")) return false; for (int k = 0; k < 6; k++) { u128 t; if (!eat(p, e, k ? ", (" : "(") || !num(p, e, t) || !eat(p, e, ", ") || !unpack2(p, e, v.Y[k], 4, 12, v.il, ", ") || !eat(p, e, ")")) return false; v.t[k] = (int)t; } return eat(p, e, "])"); }
static vector<i128> ints(const char* p, const char* e) { vector<i128> v; while (p < e) { if ((*p >= '0' && *p <= '9') || (*p == '-' && p + 1 < e && p[1] >= '0' && p[1] <= '9')) { i128 x; snum(p, e, x); v.push_back(x); } else p++; } return v; }

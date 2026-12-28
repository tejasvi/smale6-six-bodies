// fast_forms.cpp : for speed only.  The short forms LinCore, QuaCore and ChartCore: the same whole numbers and the same text as affine_forms.py, quadratic_forms.py and chart_forms.py.
// g++ -O3 -std=c++20 -shared -fPIC -o fast_forms.so fast_forms.cpp -lgmp        (GMP; called by fast_forms.py)
// The bound of the sizes is the one of the Lean definition (guard: below 2^(W-1)); there a number beyond it makes the certificate fail, here it is a fault that is named.
// A polynomial has one whole number for each term (order: degree, then as in polynomials.monos); the packed numbers of the Python programs hold the same digits.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>
#include <stdexcept>
#include <gmp.h>
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64; using std::string; using std::string_view; using std::vector;
struct Fault : std::runtime_error { using std::runtime_error::runtime_error; };
enum { MAXD = 12, MAXT = 455 };
static int cnt[MAXD + 2], deg_[MAXT]; static int16_t place_[MAXT][MAXT]; static bool ready = false; static long nstored = 0, nnewton = 0;
static int idx(int a, int b, int c) { int d = a + b + c, i = b + c; return d * (d + 1) * (d + 2) / 6 + i * (i + 1) / 2 + c; }
static void prepare() {
  static int t[MAXT][3]; int n = 0; for (int d = 0; d <= MAXD; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { t[n][0] = d - i; t[n][1] = i - j; t[n][2] = j; deg_[n++] = d; } cnt[d] = n; }
  for (int x = 0; x < MAXT; x++) for (int y = 0; y < MAXT; y++) place_[x][y] = deg_[x] + deg_[y] <= MAXD ? idx(t[x][0] + t[y][0], t[x][1] + t[y][1], t[x][2] + t[y][2]) : -1;
  ready = true;
}
// ------------------------------------------------------------------ the Newton steps (centre from the start numbers), L limbs of 64 bits
template <int L> struct num { u64 l[L]; };
template <int L> static inline void plus(num<L>& z, const num<L>& x, const num<L>& y) { u128 s = 0; for (int i = 0; i < L; i++) { s += (u128)x.l[i] + y.l[i]; z.l[i] = (u64)s; s >>= 64; } }
template <int L> static inline void minus(num<L>& z, const num<L>& x, const num<L>& y) { u128 s = 1; for (int i = 0; i < L; i++) { s += (u128)x.l[i] + (u64)~y.l[i]; z.l[i] = (u64)s; s >>= 64; } }
template <int L> static inline void addproduct(num<L>& z, const num<L>& x, const num<L>& y) { for (int i = 0; i < L; i++) { if (!x.l[i]) continue; u64 c = 0; for (int j = 0; i + j < L; j++) { u128 t = (u128)x.l[i] * y.l[j] + z.l[i + j] + c; z.l[i + j] = (u64)t; c = (u64)(t >> 64); } } }
template <> inline void addproduct<3>(num<3>& z, const num<3>& x, const num<3>& y) {
  u128 p = (u128)x.l[0] * y.l[0], q = (u128)x.l[0] * y.l[1], r = (u128)x.l[1] * y.l[0]; u64 top = x.l[0] * y.l[2] + x.l[1] * y.l[1] + x.l[2] * y.l[0];
  u128 s = (u128)z.l[0] + (u64)p; z.l[0] = (u64)s; s = (s >> 64) + z.l[1] + (u64)(p >> 64) + (u64)q + (u64)r; z.l[1] = (u64)s; z.l[2] += (u64)(s >> 64) + (u64)(q >> 64) + (u64)(r >> 64) + top; }
template <int L> static inline bool zero(const num<L>& x) { u64 o = 0; for (int i = 0; i < L; i++) o |= x.l[i]; return !o; }
template <int L> static double absolute(const num<L>& x) { num<L> n = x; if ((i64)x.l[L - 1] < 0) { num<L> z{}; minus(n, z, x); } double s = 0; for (int i = L - 1; i >= 0; i--) s = s * 0x1p64 + (double)n.l[i]; return s; }
template <int L> static num<L> small(i128 v) { num<L> z; z.l[0] = (u64)v; z.l[1] = (u64)(v >> 64); for (int i = 2; i < L; i++) z.l[i] = v < 0 ? ~(u64)0 : 0; return z; }
template <int L> struct Newton {
  typedef num<L> N; struct pol { N c[MAXT]; double size; }; struct cpol { pol r, i; };
  double LIMIT; bool large = false; vector<cpol> R; cpol X[6], Z[6], F, S, Y; pol s, t, u, v;
  void bound(pol& z, double b) { z.size = b; if (!(b < LIMIT)) large = true; }
  void norm(pol& x, int n) { double b = 0; for (int k = 0; k < n; k++) b += absolute(x.c[k]); bound(x, b); }
  void add(pol& z, const pol& x, const pol& y, int n) { for (int k = 0; k < n; k++) plus(z.c[k], x.c[k], y.c[k]); bound(z, x.size + y.size); }
  void sub(pol& z, const pol& x, const pol& y, int n) { for (int k = 0; k < n; k++) minus(z.c[k], x.c[k], y.c[k]); bound(z, x.size + y.size); }
  void clear(cpol& z, int n) { memset(z.r.c, 0, n * sizeof(N)); memset(z.i.c, 0, n * sizeof(N)); z.r.size = z.i.size = 0; }
  void copy(cpol& z, const cpol& x, int n) { memcpy(z.r.c, x.r.c, n * sizeof(N)); memcpy(z.i.c, x.i.c, n * sizeof(N)); z.r.size = x.r.size; z.i.size = x.i.size; }
  void scale(pol& z, i64 f, const pol& x, int n) { N g = small<L>(f); for (int k = 0; k < n; k++) { N o{}; addproduct(o, x.c[k], g); z.c[k] = o; } bound(z, x.size * (f < 0 ? -(double)f : (double)f)); }
  void product(pol& z, const pol& x, const pol& y, int D) {
    N o[MAXT]; memset(o, 0, cnt[D] * sizeof(N)); for (int a = 0; a < cnt[D]; a++) if (!zero(x.c[a])) { int m = cnt[D - deg_[a]]; const int16_t* p = place_[a]; for (int b = 0; b < m; b++) addproduct(o[p[b]], x.c[a], y.c[b]); }
    for (int k = 0; k < cnt[D]; k++) { for (int i = 0; i + 1 < L; i++) z.c[k].l[i] = o[k].l[i + 1]; z.c[k].l[L - 1] = (i64)o[k].l[L - 1] < 0 ? ~(u64)0 : 0; } }
  void times(cpol& z, const cpol& x, const cpol& y, int D) {
    int n = cnt[D]; if (!(2 * ((x.r.size + x.i.size) * (y.r.size + y.i.size)) < LIMIT)) large = true;
    add(s, x.r, x.i, n); product(t, y.r, s, D); add(s, y.r, y.i, n); product(u, x.i, s, D); sub(s, y.i, y.r, n); product(v, x.r, s, D);
    for (int k = 0; k < n; k++) { minus(z.r.c[k], t.c[k], u.c[k]); plus(z.i.c[k], t.c[k], v.c[k]); } norm(z.r, n); norm(z.i, n); }
  void centre(const vector<i64>& P, const vector<int>& out, int W, int cd, const i128* pc, const i128* h, const vector<i128>& x0, const vector<i128>& y0, vector<i128>& res) {
    LIMIT = 1; for (int i = 0; i < W - 1; i++) LIMIT *= 2; large = false; int lines = P.size() / 4; R.resize(lines); int nmax = cnt[cd]; for (int a = 0; a < 6; a++) { clear(X[a], nmax); X[a].r.c[0] = small<L>(x0[2 * a]); X[a].i.c[0] = small<L>(x0[2 * a + 1]); norm(X[a].r, 1); norm(X[a].i, 1); }
    for (int D = 1; D <= cd; D++) { int n = cnt[D];
      for (int q = 0; q < lines; q++) { const i64* p = &P[4 * q]; char k = (char)p[0]; cpol& z = R[q]; clear(z, n);
        if (k == 'v') { if (p[1] < 3) { z.r.c[0] = small<L>(pc[p[1]]); z.r.c[1 + p[1]] = small<L>(h[p[1]]); norm(z.r, n); } else copy(z, X[p[1] - 3], n); }
        else if (k == 'c') for (int e = 0; e < 2; e++) { pol& w = e ? z.i : z.r; w.c[0] = small<L>((i128)p[1 + e] << 64); norm(w, 1); }
        else if (k == 'a') { add(z.r, R[p[1]].r, R[p[2]].r, n); add(z.i, R[p[1]].i, R[p[2]].i, n); }
        else if (k == 's') { sub(z.r, R[p[1]].r, R[p[2]].r, n); sub(z.i, R[p[1]].i, R[p[2]].i, n); }
        else if (k == 'n') { pol w; memset(w.c, 0, n * sizeof(N)); w.size = 0; sub(z.r, w, R[p[1]].r, n); sub(z.i, w, R[p[1]].i, n); }
        else if (k == 'm') times(z, R[p[1]], R[p[2]], D);
        else if (k == 'p') { if (p[2] < 2) throw Fault("power below 2"); copy(z, R[p[1]], n); for (int m = 1; m < p[2]; m++) times(z, z, R[p[1]], D); }
        else if (k == 'k') { const cpol& A = R[p[1]]; scale(u, p[2], A.r, n); scale(v, p[3], A.i, n); sub(z.r, u, v, n); scale(u, p[2], A.i, n); scale(v, p[3], A.r, n); add(z.i, u, v, n); }
        else throw Fault("a step that this program does not know"); }
      for (int a = 0; a < 6; a++) { clear(S, n);
        for (int j = 0; j < 6; j++) { clear(Y, n); Y.r.c[0] = small<L>(y0[2 * (6 * a + j)]); Y.i.c[0] = small<L>(y0[2 * (6 * a + j) + 1]); norm(Y.r, 1); norm(Y.i, 1); times(F, Y, R[out[j]], D); add(S.r, S.r, F.r, n); add(S.i, S.i, F.i, n); }
        clear(Z[a], nmax); sub(Z[a].r, X[a].r, S.r, n); sub(Z[a].i, X[a].i, S.i, n); }
      for (int a = 0; a < 6; a++) copy(X[a], Z[a], nmax);
      if (large) throw Fault("a number near the limit of the kit"); }
    res.resize(12 * nmax);
    for (int a = 0; a < 6; a++) for (int q = 0; q < 2; q++) { const pol& w = q ? X[a].i : X[a].r; for (int k = 0; k < nmax; k++) { if (absolute(w.c[k]) > 0x1p104) throw Fault("coefficient too large"); res[(2 * a + q) * nmax + k] = ((i128)w.c[k].l[1] << 64) | w.c[k].l[0]; } } }
};
// ------------------------------------------------------------------ reading
static bool starts(string_view s, const char* p) { size_t n = strlen(p); return s.size() >= n && !memcmp(s.data(), p, n); }
static vector<i128> ints(string_view s) { vector<i128> o; size_t i = 0; while (i < s.size()) { if (s[i] >= '0' && s[i] <= '9') { bool neg = i && s[i - 1] == '-'; i128 v = 0; size_t a = i; while (i < s.size() && s[i] >= '0' && s[i] <= '9') v = v * 10 + (s[i++] - '0'); if (i - a > 37) throw Fault("a number with more than 37 digits"); o.push_back(neg ? -v : v); } else i++; } return o; }
struct Lines { string_view pc, h, rR, rI, x0, y0, nw, data; };
struct Text { string_view ns, kit; vector<Lines> c; };
static Text index_(string_view t) {
  Text T; size_t a = 0; 
  while (a < t.size()) { const char* e = (const char*)memchr(t.data() + a, '\n', t.size() - a); size_t b = e ? e - t.data() : t.size(); string_view l = t.substr(a, b - a); size_t next = b + 1;
    if (l.size() > 5) { size_t p = 0; if (l[0] == 'n' && starts(l, "noncomputable def c")) p = 19; else if (l[0] == 'd' && starts(l, "def c")) p = 5;
      if (p) { size_t q = p; long n = 0; while (q < l.size() && l[q] >= '0' && l[q] <= '9') n = n * 10 + (l[q++] - '0');
        if (q > p && q < l.size() && l[q] == '_') { size_t k = l.find(' ', q); size_t eq = l.find(":=", q);
          if (k != string_view::npos && eq != string_view::npos) { string_view key = l.substr(q + 1, k - q - 1); if ((long)T.c.size() <= n) { if (n > 2000000) throw Fault("number of a certificate"); T.c.resize(n + 1); } Lines& L = T.c[n]; string_view v = l.substr(std::min(l.size(), eq + 3));
            string_view* w = key == "pc" ? &L.pc : key == "h" ? &L.h : key == "rR" ? &L.rR : key == "rI" ? &L.rI : key == "x0" ? &L.x0 : key == "y0" ? &L.y0 : key == "nw" ? &L.nw : key == "data" ? &L.data : nullptr;
            if (w && w->empty()) { if (key == "data") { const char* e2 = next < t.size() ? (const char*)memchr(t.data() + next, '\n', t.size() - next) : nullptr; size_t b2 = e2 ? e2 - t.data() : t.size(); *w = t.substr(next, b2 - next); size_t s0 = w->find_first_not_of(' '); if (s0 != string_view::npos) *w = w->substr(s0); next = b2 + 1;
                if (l.find("FactCertData") == string_view::npos && l.find("HugeCertData") == string_view::npos) *w = string_view(); } else *w = v; } } } }
      else if (T.ns.empty() && starts(l, "namespace ")) { T.ns = l.substr(10); size_t s = T.ns.find_first_of(" \t"); if (s != string_view::npos) T.ns = T.ns.substr(0, s); }
      else if (T.kit.empty() && starts(l, "open ")) { size_t k = l.rfind("MixTMKits"); if (k != string_view::npos) { size_t f = k; while (f < l.size() && (isalnum((unsigned char)l[f]) || l[f] == '_')) f++; T.kit = l.substr(k, f - k); } } }
    a = next; }
  return T; }
static vector<i64> PROG[2]; static vector<int> OUT_[2];
struct Cert { i128 pc[3], h[3]; vector<i128> rR, rI, X; int cd, yd, gR, gM; bool huge; string_view fn, KR, KM, KC, KY, rest; };
static int kitno(string_view k) { if (k.size() < 2 || k[0] != 'K') throw Fault("kit name"); return atoi(string(k.substr(1)).c_str()); }
static string_view word(string_view& s) { size_t a = s.find_first_not_of(' '); if (a == string_view::npos) throw Fault("data line too short"); size_t b = s.find(' ', a); if (b == string_view::npos) b = s.size(); string_view w = s.substr(a, b - a); s = s.substr(std::min(s.size(), b + 1)); return w; }
static void three(string_view s, i128* o) { auto v = ints(s); if (v.size() != 3) throw Fault("three numbers expected"); for (int i = 0; i < 3; i++) o[i] = v[i]; }
static mpz_t BIG; static string BUF;
static void stored(string_view digits, const vector<i128>& ws, int nu, int cd, vector<i128>& X) {          // the centre as one whole number: signed digits, one width for each degree
  if ((int)ws.size() < cd + 1) throw Fault("widths"); BUF.assign(digits); if (mpz_set_str(BIG, BUF.c_str(), 10)) throw Fault("stored centre"); const mp_limb_t* L = mpz_limbs_read(BIG); size_t nl = mpz_size(BIG); size_t pos = 0; int nt = cnt[cd]; X.resize(2 * nu * nt);
  for (int p = 0; p < 2 * nu; p++) for (int k = 0; k < nt; k++) { int b = (int)ws[deg_[k]]; if (b < 1 || b > 104) throw Fault("width of a digit"); size_t w = pos >> 6; int s = pos & 63; u128 v = 0; u64 a0 = w < nl ? L[w] : 0, a1 = w + 1 < nl ? L[w + 1] : 0, a2 = w + 2 < nl ? L[w + 2] : 0; v = ((u128)a1 << 64 | a0) >> s; if (s) v |= (u128)a2 << (128 - s); v &= ((u128)1 << b) - 1; X[p * nt + k] = (i128)v - ((i128)1 << (b - 1)); pos += b; } }
static Newton<3>* N3; static Newton<4>* N4; static Newton<6>* N6;
static Cert load(const Text& T, long n, int W, bool centre) {
  if (n >= (long)T.c.size()) throw Fault("the certificate is not in the text"); const Lines& L = T.c[n]; if (L.pc.empty() || L.h.empty() || L.rR.empty() || L.rI.empty() || L.nw.empty() || L.data.empty()) throw Fault("a line of the certificate is missing: c" + std::to_string(n)); Cert C; three(L.pc, C.pc); three(L.h, C.h); C.rR = ints(L.rR); C.rI = ints(L.rI); if (C.rR.size() != 6 || C.rI.size() != 6) throw Fault("radii");
  string_view d = L.data; C.fn = word(d); if (C.fn != "factData" && C.fn != "factDataS0" && C.fn != "hugeData" && C.fn != "hugeDataS0") throw Fault("data line"); C.huge = C.fn[0] == 'h'; C.KR = word(d); C.KM = word(d); C.KC = word(d); C.KY = word(d); C.rest = d; C.gR = kitno(C.KR); C.gM = kitno(C.KM); int cd = kitno(C.KC), yd = kitno(C.KY); C.cd = cd; C.yd = yd; if (cd > MAXD || C.gR > MAXD || C.gM > MAXD) throw Fault("degree");
  if (!centre) return C; string_view w = L.nw;
  if (starts(w, "newton Ks 3 6 ")) { string_view s = w.substr(14); int a = atoi(string(word(s)).c_str()), b = atoi(string(word(s)).c_str()); if (a != cd || b != yd) throw Fault("degrees of the centre"); int f = w.find("MixHoTM.RowsFM1.prog") != string_view::npos ? 0 : w.find("MixHoTM.RowsHM1.prog") != string_view::npos ? 1 : -1; if (f < 0 || f != (int)C.huge) throw Fault("rows"); auto x0 = ints(L.x0), y0 = ints(L.y0); if (x0.size() != 12 || y0.size() != 72) throw Fault("start numbers");
    if (W <= 192) N3->centre(PROG[f], OUT_[f], W, cd, C.pc, C.h, x0, y0, C.X); else if (W == 256) N4->centre(PROG[f], OUT_[f], W, cd, C.pc, C.h, x0, y0, C.X); else N6->centre(PROG[f], OUT_[f], W, cd, C.pc, C.h, x0, y0, C.X); nnewton++; }
  else if (starts(w, "((SWXC.V2.cX ")) { string_view s = w.substr(13); int nu = atoi(string(word(s)).c_str()); string_view pl = word(s); if (nu != 6 || cd != 8 || (pl == "SWXC.V2.pl8a") != (W == 160)) throw Fault("stored centre, form 1"); size_t a = s.find('['), b = s.find(']'), e = s.find(')', b); if (a == string_view::npos || b == string_view::npos || e == string_view::npos) throw Fault("stored centre, form 1"); stored(s.substr(b + 2, e - b - 2), ints(s.substr(a, b - a)), 6, cd, C.X); nstored++; }
  else if (starts(w, "storedX ")) { string_view s = w.substr(8); int a = atoi(string(word(s)).c_str()), b = atoi(string(word(s)).c_str()); string_view r = word(s); int nu = atoi(string(word(s)).c_str()); string_view pl = word(s); if (a != 8 || a != cd || b != yd || nu != 6 || (r == "RowsHM1") != C.huge || (pl == "SWXC.V2.pl8a") != (W == 160)) throw Fault("stored centre, form 2"); size_t p = s.find('['), q = s.find(']'); stored(s.substr(q + 2), ints(s.substr(p, q - p)), 6, cd, C.X); nstored++; }
  else throw Fault("a form of the centre that this program does not know");
  i128 top = (i128)1 << 104; for (i128 x : C.X) if (x > top || x < -top) throw Fault("coefficient too large"); return C; }
// ------------------------------------------------------------------ writing
static void dec(string& o, i128 v) { char b[48]; int n = 48; bool neg = v < 0; u128 u = neg ? -(u128)v : (u128)v; do { u64 r; if (u >> 64) { u128 q = u / 1000000000000000000ull; r = (u64)(u - q * 1000000000000000000ull); u = q; for (int i = 0; i < 18; i++) { b[--n] = '0' + r % 10; r /= 10; } } else { u64 w = (u64)u; do { b[--n] = '0' + w % 10; w /= 10; } while (w); u = 0; } } while (u); if (neg) o += '-'; o.append(b + n, 48 - n); }
static void z(string& o, i128 v) { if (v < 0) { o += '('; dec(o, v); o += ')'; } else dec(o, v); }
static void z(string& o, mpz_srcptr v) { size_t n = mpz_sizeinbase(v, 10) + 2; vector<char> b(n + 1); mpz_get_str(b.data(), 10, v); if (mpz_sgn(v) < 0) { o += '('; o += b.data(); o += ')'; } else o += b.data(); }
static bool wordchar(char c) { return isalnum((unsigned char)c) || c == '_'; }
static string full(string_view s, const string& c, string_view ns, bool third) {       // the names of the certificate get their namespace
  string r(s); if (third) { size_t p = r.find(" rfl rfl "); if (p == string::npos || r.find(" rfl rfl ", p + 1) != string::npos) throw Fault("rfl rfl"); r.replace(p, 9, " rfl rfl rfl "); } string o, k = c + "_"; o.reserve(3 * r.size());
  for (size_t i = 0; i < r.size();) { if (r[i] == 'c' && !r.compare(i, k.size(), k) && (i == 0 || (!wordchar(r[i - 1]) && r[i - 1] != '.')) && i + k.size() < r.size() && wordchar(r[i + k.size()])) { o += ns; o += '.'; size_t j = i; while (j < r.size() && wordchar(r[j])) o += r[j++]; i = j; } else if (!r.compare(i, 6, "(andL ")) { o += '('; o += ns; o += ".andL "; i += 6; } else o += r[i++]; } return o; }
static i128 fdiv(i128 a, i128 b) { i128 q = a / b; if (a % b != 0 && (a < 0) != (b < 0)) q--; return q; }
static i128 rnd(i128 a, i128 b) { return fdiv(2 * a + b, 2 * b); }
static i128 mag(i128 x) { return x < 0 ? -x : x; }
struct Env { int nt, all; const i128* d[2]; i128 e[2]; };                               // entry of the environment: digits up to degree gM, what is above and the radius
static Env entry(const Cert& C, int j) { Env E; int top = std::min(C.cd, C.gR), m = std::min(C.gM, top); E.nt = cnt[m]; int full_ = cnt[C.cd]; for (int q = 0; q < 2; q++) { E.d[q] = &C.X[(2 * j + q) * full_]; i128 s = 0; for (int k = E.nt; k < cnt[top]; k++) s += mag(E.d[q][k]); E.e[q] = s + (q ? C.rI[j] : C.rR[j]); } return E; }
static void envmof(string& o, const Cert& C, const string& c, string_view ns, int nu = 6) { o += "(envMof "; o += C.KR; o += ' '; o += C.KM; o += ' '; o += std::to_string(nu); for (const char* k : {"_pc", "_h", "_rR", "_rI"}) { o += ' '; o += ns; o += '.'; o += c; o += k; } o += " (xR "; o += C.KR; o += ' '; o += C.KC; o += ' '; o += ns; o += '.'; o += c; o += "_nw.1))"; }
static void linear(string& o, const Cert& C, int j) {                                   // 1024 z - (m1 rho2 + m2 rho3 + m3 s): one form
  Env E = entry(C, j); i128 m[2][3], c0[2], r[2]; for (int q = 0; q < 2; q++) { const i128* d = E.d[q]; c0[q] = 1024 * d[0]; i128 s = 0; for (int i = 0; i < 3; i++) { m[q][i] = rnd(1024 * d[1 + i], C.h[i]); if (mag(m[q][i]) > ((i128)1 << 58)) throw Fault("slope too large"); c0[q] -= m[q][i] * C.pc[i]; s += mag(1024 * d[1 + i] - m[q][i] * C.h[i]); } for (int k = 4; k < E.nt; k++) s += 1024 * mag(d[k]); r[q] = s + 1024 * E.e[q]; }
  o += "⟨"; for (int i = 0; i < 3; i++) { o += '('; z(o, m[0][i]); o += ", "; z(o, m[1][i]); o += "), "; } z(o, c0[0]); o += ", "; z(o, c0[1]); o += ", "; z(o, r[0]); o += ", "; z(o, r[1]); o += "⟩"; }
static void suffix(string& o, const Cert& C, const char* what) { o += what; o += C.huge ? "_huge" : "_fact"; if (C.fn.size() > 8) o += "S0"; }
static void kits4(string& o, const Cert& C) { o += ' '; o += C.KR; o += ' '; o += C.KM; o += ' '; o += C.KC; o += ' '; o += C.KY; o += ' '; }
static string hM(const Cert& C) { string_view r = C.rest; word(r); return string(word(r)); }
static void lin_block(string& o, const Cert& C, const string& c, string_view ns) {
  string h = hM(C); const char* kd = C.huge ? "huge" : "fact"; o += "noncomputable def " + c + "_lf : LinF := ⟨"; o += C.huge ? "true" : "false"; o += ", "; for (int k = 0; k < 6; k++) { if (k) o += ", "; linear(o, C, k); } o += "⟩\nset_option maxHeartbeats 0 in\ntheorem " + c + "_lok : linAllB "; o += C.KM; o += ' ' + h + ' '; envmof(o, C, c, ns); o += ' ' + c + "_lf = true := by decide +kernel\n";
  o += "theorem " + c + "_lin : LinIn (MixHoTM.Cell."; o += kd; o += "Slot "; o += ns; o += '.' + c + "_data) " + c + "_lf :=\n  "; suffix(o, C, "linInA"); kits4(o, C); o += full(C.rest, c, ns, true); o += ' ' + c + "_lf rfl " + c + "_lok\n"; }
static void chart_block(string& o, const Cert& C, const string& c, string_view ns) {
  o += "noncomputable def " + c + "_CD : List (ℤ × ℤ × ℕ × ℕ × ℕ) := ["; for (int j = 1; j < 6; j++) { Env E = entry(C, j); i128 r[2]; for (int q = 0; q < 2; q++) { i128 s = 0; for (int k = 1; k < E.nt; k++) s += mag(E.d[q][k]); r[q] = s + E.e[q]; } if (j > 1) o += ", "; o += '('; z(o, E.d[0][0]); o += ", "; z(o, E.d[1][0]); o += ", 64, "; z(o, r[0]); o += ", "; z(o, r[1]); o += ')'; }
  o += "]\nset_option maxHeartbeats 0 in\ntheorem " + c + "_cok : chartB "; o += C.KM; o += ' '; envmof(o, C, c, ns); o += ' ' + c + "_CD = true := by decide +kernel\n"; o += "theorem " + c + "_in : ChartInS (MixHoTM.Cell."; o += C.huge ? "huge" : "fact"; o += "Cert "; o += ns; o += '.' + c + "_data) (chartH "; o += C.KM; o += ' ' + c + "_CD) :=\n  "; suffix(o, C, "chartIn"); kits4(o, C); o += full(C.rest, c, ns, false); o += ' ' + c + "_CD " + c + "_cok\n"; }
struct Z { mpz_t v; Z() { mpz_init(v); } ~Z() { mpz_clear(v); } Z(const Z&) = delete; operator mpz_ptr() { return v; } };
static void set(mpz_ptr r, i128 x) { bool n = x < 0; u128 u = n ? -(u128)x : (u128)x; mpz_set_ui(r, (u64)(u >> 64)); mpz_mul_2exp(r, r, 64); mpz_add_ui(r, r, (u64)u); if (n) mpz_neg(r, r); }
static void rq(mpz_ptr r, mpz_srcptr a, mpz_srcptr b) { static Z t, u; mpz_mul_2exp(t, a, 1); mpz_add(t, t, b); mpz_mul_2exp(u, b, 1); mpz_fdiv_q(r, t, u); }
static void qua_block(string& o, const Cert& C, const string& c, string_view ns) {
  if (C.gM < 2) throw Fault("kit too small"); static Z P[3], H[3], m[2][3], n[2][6], t, u, w, D, dg[2][4 + 6], A[2][4], pr[3][10], cr[2], rr[2]; static const int IJ[6][2] = {{0, 0}, {0, 1}, {0, 2}, {1, 1}, {1, 2}, {2, 2}}; static int QX[6]; for (int k = 0; k < 6; k++) { int e[3] = {0, 0, 0}; e[IJ[k][0]]++; e[IJ[k][1]]++; QX[k] = idx(e[0], e[1], e[2]); }
  Env E = entry(C, 0); for (int i = 0; i < 3; i++) { set(P[i], C.pc[i]); set(H[i], C.h[i]); } auto pair = [](int a, int b) { if (a > b) std::swap(a, b); return a == 0 ? b : a == 1 ? 2 + b : 5; };
  for (int q = 0; q < 2; q++) { for (int i = 0; i < 3; i++) { int a = (i + 1) % 3, b = (i + 2) % 3; const i128* d = E.d[q];
      set(t, d[1 + i]); mpz_mul(t, t, H[i]); mpz_mul(t, t, H[a]); mpz_mul(t, t, H[b]);                                     // d_i h_i h_a h_b
      set(u, 2 * d[QX[pair(i, i)]]); mpz_mul(u, u, P[i]); mpz_mul(u, u, H[a]); mpz_mul(u, u, H[b]); mpz_sub(t, t, u);
      set(u, d[QX[pair(i, a)]]); mpz_mul(u, u, P[a]); mpz_mul(u, u, H[i]); mpz_mul(u, u, H[b]); mpz_sub(t, t, u);
      set(u, d[QX[pair(i, b)]]); mpz_mul(u, u, P[b]); mpz_mul(u, u, H[i]); mpz_mul(u, u, H[a]); mpz_sub(t, t, u);
      mpz_mul_2exp(t, t, 10); mpz_mul(D, H[i], H[i]); mpz_mul(D, D, H[a]); mpz_mul(D, D, H[b]); rq(m[q][i], t, D); }
    for (int k = 0; k < 6; k++) { set(t, E.d[q][QX[k]]); mpz_mul_2exp(t, t, 74); mpz_mul(D, H[IJ[k][0]], H[IJ[k][1]]); rq(n[q][k], t, D); } }
  for (int q = 0; q < 2; q++) for (int k = 0; k < 10; k++) { set(dg[q][k], E.d[q][k]); mpz_mul_2exp(dg[q][k], dg[q][k], 10); }
  for (int i = 0; i < 3; i++) {                                                          // rho_i times (sum over k >= i of n_ik rho_k, + m_i), each coefficient cut downwards by 64 bits
    for (int q = 0; q < 2; q++) { mpz_mul_2exp(A[q][0], m[q][i], 64); for (int k = 0; k < 3; k++) if (k >= i) { mpz_addmul(A[q][0], n[q][pair(i, k)], P[k]); mpz_mul(A[q][1 + k], n[q][pair(i, k)], H[k]); } else mpz_set_ui(A[q][1 + k], 0); }
    auto mult = [&](Z* r, mpz_ptr* L) { for (int k = 0; k < 10; k++) mpz_set_ui(r[k], 0); mpz_mul(r[0], P[i], L[0]); for (int k = 0; k < 3; k++) mpz_mul(r[1 + k], P[i], L[1 + k]); mpz_addmul(r[1 + i], H[i], L[0]); for (int k = 0; k < 3; k++) mpz_addmul(r[QX[pair(i, k)]], H[i], L[1 + k]); for (int k = 0; k < 10; k++) mpz_fdiv_q_2exp(r[k], r[k], 64); };
    mpz_ptr c_[4], dc[4]; static Z df[4]; for (int k = 0; k < 4; k++) { c_[k] = A[0][k]; mpz_sub(df[k], A[1][k], A[0][k]); dc[k] = df[k]; } mult(pr[0], c_); mult(pr[1], dc); for (int k = 0; k < 10; k++) { mpz_sub(dg[0][k], dg[0][k], pr[0][k]); mpz_sub(dg[1][k], dg[1][k], pr[0][k]); mpz_sub(dg[1][k], dg[1][k], pr[1][k]); } }
  for (int q = 0; q < 2; q++) { i128 s = 0; for (int k = 10; k < E.nt; k++) s += mag(E.d[q][k]); s = 1024 * (s + E.e[q]) + 6 * cnt[C.gM]; set(rr[q], s); for (int k = 1; k < 10; k++) { mpz_abs(t, dg[q][k]); mpz_add(rr[q], rr[q], t); } mpz_set(cr[q], dg[q][0]); }
  string h = hM(C); o += "noncomputable def " + c + "_qf : QuaE := ⟨"; for (int k = 0; k < 9; k++) { o += '('; z(o, k < 3 ? (mpz_srcptr)m[0][k] : (mpz_srcptr)n[0][k - 3]); o += ", "; z(o, k < 3 ? (mpz_srcptr)m[1][k] : (mpz_srcptr)n[1][k - 3]); o += "), "; } z(o, (mpz_srcptr)cr[0]); o += ", "; z(o, (mpz_srcptr)cr[1]); o += ", "; z(o, (mpz_srcptr)rr[0]); o += ", "; z(o, (mpz_srcptr)rr[1]); o += "⟩\n";
  o += "set_option maxHeartbeats 0 in\ntheorem " + c + "_qok : quaB "; o += C.KM; o += ' ' + h + ' '; envmof(o, C, c, ns); o += ' ' + c + "_qf = true := by decide +kernel\n"; o += "theorem " + c + "_qua : QuaIn (MixHoTM.Cell."; o += C.huge ? "huge" : "fact"; o += "Slot "; o += ns; o += '.' + c + "_data) " + c + "_qf :=\n  "; suffix(o, C, "quaInA"); kits4(o, C); o += full(C.rest, c, ns, true); o += ' ' + c + "_qf " + c + "_qok\n"; }
extern "C" {
void rows(int which, int n, const i64* prog, const int32_t* out) { if (!ready) { prepare(); mpz_init(BIG); N3 = new Newton<3>; N4 = new Newton<4>; N6 = new Newton<6>; } PROG[which].assign(prog, prog + 4 * n); OUT_[which].assign(out, out + 6); }
void counts(long* o) { o[0] = nstored; o[1] = nnewton; }
// req: lines  family letter (L, Q, C) TAB name of the short form's module TAB numbers (0-3,7).  Answer: for each line 8 bytes length (negative: fault, then the reason) and the section of the text.
char* sections(const char* text, long len, const char* mod, const char* req, long* size) {
  string o; Text T; int W = 0; string fault; try { T = index_(string_view(text, len)); W = T.kit == "MixTMKits5" ? 160 : T.kit == "MixTMKitsW192" ? 192 : T.kit == "MixTMKitsW256" ? 256 : T.kit == "MixTMKitsW384" ? 384 : 0; if (!W || T.ns.empty()) throw Fault("kit or namespace"); } catch (const std::exception& e) { fault = e.what(); }
  vector<std::pair<long, Cert>> kept; string_view R(req);
  while (!R.empty()) { size_t e = R.find('\n'); string_view l = R.substr(0, e); R = e == string_view::npos ? string_view() : R.substr(e + 1); if (l.empty()) continue; string s; i64 n;
    try { if (!fault.empty()) throw Fault(fault); size_t a = l.find('\t'), b = l.find('\t', a + 1); char f = l[0]; string_view g = l.substr(a + 1, b - a - 1), cs = l.substr(b + 1); vector<long> C; size_t i = 0; while (i < cs.size()) { long x = 0, y; while (i < cs.size() && isdigit((unsigned char)cs[i])) x = x * 10 + (cs[i++] - '0'); y = x; if (i < cs.size() && cs[i] == '-') { i++; y = 0; while (i < cs.size() && isdigit((unsigned char)cs[i])) y = y * 10 + (cs[i++] - '0'); } for (long k = x; k <= y; k++) C.push_back(k); if (i < cs.size()) { if (cs[i] != ',') throw Fault("list of numbers"); i++; } }
      s += "namespace "; s += g; s += '.'; s += mod; s += "\n\nopen MixTM5 MixTMC6 MixTMS "; s += T.kit; s += " M1LA\n\n"; bool first = true;
      for (long k : C) { Cert* p = nullptr; for (auto& x : kept) if (x.first == k) p = &x.second; if (!p) { kept.emplace_back(k, load(T, k, W, true)); p = &kept.back().second; } if (!first) s += '\n'; first = false; string c = "c" + std::to_string(k); if (f == 'L') lin_block(s, *p, c, T.ns); else if (f == 'Q') qua_block(s, *p, c, T.ns); else if (f == 'C') chart_block(s, *p, c, T.ns); else throw Fault("family"); }
      s += "\nend "; s += g; s += '.'; s += mod; s += f == 'C' ? "\n" : "\n\n"; n = s.size(); }
    catch (const std::exception& x) { s = x.what(); n = -(i64)s.size() - 1; }
    o.append((const char*)&n, 8); o += s; }
  char* r = (char*)malloc(o.size() + 1); memcpy(r, o.data(), o.size()); *size = o.size(); return r; }
void release(char* p) { free(p); }
}

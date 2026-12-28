// texts.h: the Lean text of a file P1L.ChildBL.<cell>.<leaf> from its numbers, and back; also of the older files P1L.ChildB.<cell>, which hold the
// records of all leaves of a cell, one block after the other.
// A polynomial stands in the text as one natural number: 8 bits e, 8 bits w, 10 bits m, then m fields of w bits, each with the sign in its lowest bit and
// the size above it, in units of 2^e; the coefficients come by degree, then by the exponents of the third, second and first parameter.
#pragma once
#include "record.h"
#include <cstring>
#include <string>
typedef unsigned __int128 u128;
struct Text { std::string cell, leaf; int form = 0; File f; std::vector<i128> U[4], U6[4], Y6[8]; int64_t ur[2] = {0, 0}, ur6[2] = {0, 0}; bool own = false; std::vector<int> wit; };   // form 0, 1: the two heads
static std::string dec(i128 v) { if (v == 0) return "0"; bool g = v < 0; u128 a = g ? (u128)(-v) : (u128)v; std::string s; while (a) { s.insert(s.begin(), (char)('0' + (int)(a % 10))); a /= 10; } return g ? "-" + s : s; }
static std::string hx(u128 v) { if (!v) return "0x0"; char b[40]; int n = 0; while (v) { b[n++] = "0123456789abcdef"[(int)(v & 15)]; v >>= 4; } std::string s = "0x"; while (n) s += b[--n]; return s; }
static u128 zig(i128 v) { return v >= 0 ? (u128)v << 1 : ((u128)(-(v + 1)) << 1) + 1; }
static u128 absu(i128 v) { return v < 0 ? (u128)(-v) : (u128)v; }
static int len(u128 v) { int n = 0; while (v) { n++; v >>= 1; } return n; }
static std::string pack(const std::vector<i128>& v) {
    int m = 0, e = 0, w = 0; for (int i = 0; i < (int)v.size(); i++) if (v[i] != 0) m = i + 1; bool any = false; for (int i = 0; i < m; i++) if (v[i] != 0) { u128 a = absu(v[i]); int z = 0; while (!(a & 1)) a >>= 1, z++; if (!any || z < e) e = z; any = true; } if (e > 255) e = 255;
    for (int i = 0; i < m; i++) w = std::max(w, len(absu(v[i]) >> e)); w++;
    std::vector<uint8_t> b((26 + (size_t)w * m) / 4 + 34, 0); size_t p = 0; auto put = [&](u128 x, int n) { for (int k = 0; k < n;) { int o = (int)(p & 3), t = std::min(4 - o, n - k); b[p >> 2] |= (uint8_t)(((x >> k) & ((1u << t) - 1)) << o); p += t; k += t; } };
    put((u128)e, 8); put((u128)w, 8); put((u128)m, 10); for (int i = 0; i < m; i++) put((absu(v[i]) >> e) << 1 | (v[i] < 0 ? 1 : 0), w);
    size_t n = b.size(); while (n > 1 && !b[n - 1]) n--; std::string s = "0x"; s.reserve(n + 2); while (n) s += "0123456789abcdef"[b[--n]]; return s;
}
static bool unpack(const std::string& s, int n, std::vector<i128>& v) {
    v.assign(n, 0); if (s.size() < 3 || s[0] != '0' || s[1] != 'x') return false; size_t L = s.size() - 2; auto nib = [&](size_t k) -> int { if (k >= L) return 0; char c = s[s.size() - 1 - k]; return c <= '9' ? c - '0' : c - 'a' + 10; }; size_t p = 0;
    auto get = [&](int m) { u128 x = 0; for (int k = 0; k < m;) { int o = (int)(p & 3), t = std::min(4 - o, m - k); x |= (u128)((nib(p >> 2) >> o) & ((1 << t) - 1)) << k; p += t; k += t; } return x; };
    int e = (int)get(8), w = (int)get(8), m = (int)get(10); if (m > n || w > 126) return false; for (int i = 0; i < m; i++) { u128 g = get(w); i128 a = (i128)(g >> 1) << e; v[i] = g & 1 ? -a : a; } return true;
}
// ---- the first of the five coordinates in which two records stand apart: (centre distance)^2 > (sum of the radii)^2, at a common scale
struct Disc { i128 r, i, R; };
static Disc disc(const Rec& q, int j) { Disc o; o.r = q.X[2 * j][0]; o.i = q.X[2 * j + 1][0]; o.R = q.rad[j]; for (int k = 0; k < 2; k++) for (size_t t = 1; t < q.X[0].size(); t++) o.R += (i128)absu(q.X[2 * j + k][t]); return o; }
struct u256 { u128 h, l; };
static u256 square(u128 a) { uint64_t x = (uint64_t)a, y = (uint64_t)(a >> 64); u128 ll = (u128)x * x, m = (u128)x * y, hh = (u128)y * y; u256 r; u128 t = (ll >> 64) + (uint64_t)m + (uint64_t)m; r.l = t << 64 | (uint64_t)ll; r.h = hh + (m >> 64) + (m >> 64) + (t >> 64); return r; }
static u256 plus(u256 a, u256 b) { u256 r; r.l = a.l + b.l; r.h = a.h + b.h + (r.l < a.l ? 1 : 0); return r; }
static bool less(u256 a, u256 b) { return a.h < b.h || (a.h == b.h && a.l < b.l); }
static int apart(const Rec& p, const Rec& q, const Disc* P, const Disc* Q) { for (int j = 0; j < 5; j++) { int a = std::max(p.ce[j] - q.ce[j], 0), b = std::max(q.ce[j] - p.ce[j], 0); if (a > 40 || b > 40) return -1; i128 r = (P[j].r << a) - (Q[j].r << b), i = (P[j].i << a) - (Q[j].i << b), T = (P[j].R << a) + (Q[j].R << b); if (less(square(absu(T)), plus(square(absu(r)), square(absu(i))))) return j; } return -1; }
static std::vector<int> witness(const std::vector<Rec>& R) { int n = (int)R.size(); std::vector<Disc> D(5 * n); for (int i = 0; i < n; i++) for (int j = 0; j < 5; j++) D[5 * i + j] = disc(R[i], j); std::vector<int> w; for (int i = 0; i < n; i++) for (int k = i + 1; k < n; k++) w.push_back(apart(R[i], R[k], &D[5 * i], &D[5 * k])); return w; }
// ---- the text
static std::string closing(const std::vector<const Text*>& B) { std::string o; for (auto t : B) { o += "#print axioms P1L.ChildB." + t->cell + "." + t->leaf + ".crec_ok\n"; if (t->own) o += "#print axioms P1L.ChildB." + t->cell + "." + t->leaf + ".own_ok\n"; } return o + "\n"; }
static std::string block(const Text& T);
static std::string write_text(const Text& T) {
    const File& F = T.f; bool t10 = F.d == 10; std::string mod = "P1L.ChildBL." + T.cell + "." + T.leaf, ns = "P1L.ChildB." + T.cell + "." + T.leaf, box = T.cell.substr(T.cell.find('.') + 1), o;
    o = "import D3PTMN3BRec_v1\nimport N3BComposeV1\nimport N3BChildRecDefsV1\n"; if (T.own) o += "import N3BRootQDefsV1\n"; if (t10) o += "import N3BRec10DefsV1\n"; 
    o += "\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n/-! " + mod;
    if (T.form == 0) o += " (generated by npcP1lean1 tools/p1l_emit_v3.py = pmReplay2 n3b_childbox_emit_v3 rec_lines; do not edit): the NECK3 child record " + T.leaf + " of P1-ring sub-box " + box + " (n3open1 route B v3g), namespace " + ns + ". -/\n\n";
    else o += " (generated by npcP1lean1 tools/p1l_emit_v7.py; do not edit): the NECK3 child record " + T.leaf + " (d=" + std::to_string(F.d) + ") of P1-ring sub-box " + box + ", namespace " + ns + ". -/\n\n";
    return o + block(T) + closing({&T});
}
static std::string block(const Text& T) {                                        // the records of one leaf
    const File& F = T.f; int n = (int)F.rec.size(); bool t10 = F.d == 10; std::string ns = "P1L.ChildB." + T.cell + "." + T.leaf, o;
    o += "namespace " + ns + "\n\nopen D3PTM.N3B\n\nnoncomputable def bx : List Int := ["; for (int i = 0; i < 6; i++) o += (i ? ", " : "") + dec(F.box[i]); o += "]\nnoncomputable def rl : List Nat := ["; for (int i = 0; i < 4; i++) o += pack(T.U[i]) + ", "; o += hx((u128)T.ur[0]) + ", " + hx((u128)T.ur[1]) + "]\n";
    if (T.own) { o += "noncomputable def rl6 : List Nat := ["; for (int i = 0; i < 4; i++) o += pack(T.U6[i]) + ", "; o += hx((u128)T.ur6[0]) + ", " + hx((u128)T.ur6[1]); for (int i = 0; i < 8; i++) o += ", " + pack(T.Y6[i]); o += "]\n"; }
    for (int i = 0; i < n; i++) { const Rec& r = F.rec[i]; o += "noncomputable def c" + std::to_string(i) + " : List Nat := ["; for (int j = 0; j < 5; j++) o += hx((u128)(r.re[j] + 60)) + ", "; for (int j = 0; j < 5; j++) o += hx((u128)(r.ce[j] + 60)) + ", "; for (int j = 0; j < 10; j++) o += pack(r.X[j]) + ", "; for (int j = 0; j < 5; j++) o += hx((u128)r.rad[j]) + ", "; for (int j = 0; j < 50; j++) o += pack(r.Y[j]) + ", ";
        for (int j = 0; j < 5; j++) { Disc q = disc(r, j); o += hx(zig(q.r)) + ", " + hx(zig(q.i)) + ", " + hx((u128)q.R) + (j < 4 ? ", " : "]\n"); } }
    size_t k = 0; for (int i = 0; i + 1 < n; i++) { o += "noncomputable def w" + std::to_string(i) + " : List Nat := ["; for (int j = i + 1; j < n; j++) o += (j > i + 1 ? ", " : "") + std::to_string(T.wit[k++]); o += "]\n"; }
    std::string dc = t10 ? "decC10" : "decC", dr = t10 ? "decR10" : "decR"; for (int i = 0; i < n; i++) o += "theorem cls_" + std::to_string(i) + " : " + (t10 ? "classOK10 (cpins10 bx (" : "classOK (cpins bx (") + dr + " rl)) (" + dc + " c" + std::to_string(i) + ") = true := by decide +kernel\n";
    if (T.own) o += "theorem own_ok : N3BQ.rootOKq bx (decR rl6) = true := by decide +kernel\n";
    std::vector<std::string> ls(n + 1), wn(n + 1); std::string t; for (int i = n - 1; i >= 0; i--) { t = dc + " c" + std::to_string(i) + (t.empty() ? "" : ", " + t); ls[i] = "[" + t + "]"; } wn[n > 0 ? n - 1 : 0] = "[]"; for (int i = n - 2; i >= 0; i--) wn[i] = "(w" + std::to_string(i) + " ++ " + wn[i + 1] + ")";
    for (int i = 0; i + 1 < n; i++) o += "theorem row_" + std::to_string(i) + " : (pairsFrom (" + dc + " c" + std::to_string(i) + ") " + ls[i + 1] + " w" + std::to_string(i) + ").1 = true := by decide +kernel\n";
    o += "noncomputable def cs : List CRec := " + ls[0] + "\nnoncomputable def ws : List Nat := " + wn[0] + "\ntheorem crec_ok : " + (t10 ? "D3PTM.N3B.crecOK10" : "N3B.Child.crecOK") + " bx (" + dr + " rl) cs ws = true :=\n  " + (t10 ? "D3PTM.N3B.crecOK10_of_parts" : "N3B.Child.crecOK_of_parts") + "\n    (by simp only [cs, List.all_cons, List.all_nil, ";
    for (int i = 0; i < n; i++) o += "cls_" + std::to_string(i) + ", "; o += "Bool.and_true, Bool.true_and])\n    rfl\n    (by\n      simp only [cs, ws]\n";
    for (int i = 0; i + 1 < n; i++) o += "      rw [Compose.disjOK_cons_append (" + dc + " c" + std::to_string(i) + ") " + ls[i + 1] + " w" + std::to_string(i) + " " + wn[i + 1] + " rfl, row_" + std::to_string(i) + ", Bool.true_and]\n";
    return o + "      rfl)\n\nend " + ns + "\n\n";
}
static std::vector<std::string> fields(const std::string& s) { std::vector<std::string> r; size_t p = 0; while (p < s.size()) { size_t q = s.find(", ", p); if (q == std::string::npos) q = s.size(); r.push_back(s.substr(p, q - p)); p = q + 2; } return r; }
static bool read_block(const std::string& s, size_t p, size_t to, const Basis* B6, const Basis* B10, Text& T);
static bool read_text(const std::string& s, const Basis* B6, const Basis* B10, Text& T) {
    size_t p = s.find("\n/-! P1L.ChildBL."); if (p == std::string::npos) return false; p += 17; size_t q = s.find(' ', p); std::string m = s.substr(p, q - p); size_t k = m.rfind('.'); T.cell = m.substr(0, k); T.leaf = m.substr(k + 1); T.form = s.compare(q, 60, " (generated by npcP1lean1 tools/p1l_emit_v3.py = pmReplay2 n3b") == 0 || s.find("p1l_emit_v3.py = pmReplay2", q) < q + 60 ? 0 : 1; T.f.d = s.find("\nimport N3BRec10DefsV1\n") != std::string::npos ? 10 : 6; return read_block(s, 0, s.size(), B6, B10, T);
}
static bool read_block(const std::string& s, size_t p, size_t to, const Basis* B6, const Basis* B10, Text& T) {
    int n = (T.f.d == 6 ? B6 : B10)->n; T.own = false; T.f.rec.clear(); T.wit.clear(); T.f.box.clear();
    while (p < to) { size_t e = s.find('\n', p); if (e == std::string::npos) e = s.size(); if (s.compare(p, 18, "noncomputable def ") == 0) {
            size_t a = p + 18, b = s.find(' ', a), c = s.find(":= [", b); std::string name = s.substr(a, b - a); if (c != std::string::npos && c < e && s[e - 1] == ']') { std::string body = s.substr(c + 4, e - 1 - c - 4);
                if (name == "bx") { for (auto& x : fields(body)) { bool g = x[0] == '-'; i128 v = 0; for (size_t i = g; i < x.size(); i++) v = v * 10 + (x[i] - '0'); T.f.box.push_back(g ? -v : v); } if (T.f.box.size() != 6) return false; }
                else if (name == "rl" || name == "rl6") { auto f = fields(body); bool six = name == "rl6"; int nn = six ? B6->n : n; if (f.size() != (six ? 14u : 6u)) return false; for (int i = 0; i < 4; i++) if (!unpack(f[i], nn, six ? T.U6[i] : T.U[i])) return false; for (int i = 0; i < 2; i++) (six ? T.ur6 : T.ur)[i] = std::stoll(f[4 + i], nullptr, 16); if (six) { T.own = true; for (int i = 0; i < 8; i++) if (!unpack(f[6 + i], nn, T.Y6[i])) return false; } }
                else if (name[0] == 'c' && name.size() > 1 && isdigit(name[1])) { auto f = fields(body); if (f.size() != 90) return false; Rec r; for (int i = 0; i < 5; i++) r.re[i] = std::stoi(f[i], nullptr, 16) - 60, r.ce[i] = std::stoi(f[5 + i], nullptr, 16) - 60, r.rad[i] = std::stoll(f[20 + i], nullptr, 16); for (int i = 0; i < 10; i++) if (!unpack(f[10 + i], n, r.X[i])) return false; const Basis& B = T.f.d == 6 ? *B6 : *B10; int dy = 0; for (int i = 0; i < 50; i++) { if (!unpack(f[25 + i], n, r.Y[i])) return false; for (int t = 0; t < n; t++) if (r.Y[i][t] != 0) dy = std::max(dy, B.deg[t]); } r.dY = dy; T.f.rec.push_back(r); }
                else if (name[0] == 'w' && name.size() > 1 && isdigit(name[1])) for (auto& x : fields(body)) T.wit.push_back(std::stoi(x)); } }
        p = e + 1; }
    return !T.f.rec.empty() && T.wit.size() == T.f.rec.size() * (T.f.rec.size() - 1) / 2;
}
// ---- an older file: its head as it stands, then the blocks
static std::string write_many(const std::string& head, const std::vector<Text>& B) { std::string o = head; std::vector<const Text*> P; for (auto& t : B) { o += block(t); P.push_back(&t); } return o + closing(P); }
static bool read_many(const std::string& s, const std::string& cell, const Basis* B6, const Basis* B10, std::string& head, std::vector<Text>& B) {
    std::string ns = "namespace P1L.ChildB." + cell + "."; size_t p = s.find("\n" + ns); if (p == std::string::npos) return false; p++; head = s.substr(0, p); if (head.size() > 60000) return false;
    while (s.compare(p, ns.size(), ns) == 0) { size_t e = s.find('\n', p); Text T; T.cell = cell; T.leaf = s.substr(p + ns.size(), e - p - ns.size()); if (T.leaf.empty() || T.leaf.size() > 60) return false; std::string end = "\nend P1L.ChildB." + cell + "." + T.leaf + "\n\n"; size_t q = s.find(end, e); if (q == std::string::npos) return false; T.f.d = s.find("decC10 c0", e) < q ? 10 : 6; if (!read_block(s, p, q + 1, B6, B10, T)) return false; B.push_back(T); p = q + end.size(); }
    return !B.empty();
}

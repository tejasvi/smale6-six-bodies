// kills.cpp : the kill modules of slanted and bent boxes as Lean text, from a short table.
//   kills TABLE MODULE                 the text of one module, to standard output
//   kills -write TABLE NAMES OUT PART PARTS   the texts of all modules named in NAMES (one a line) that stand in the table, each at OUT/<its path>.lean; every PARTS-th of them
//   kills -check TABLE SUMS PART PARTS  every PARTS-th module of the table that stands in SUMS (module TAB sha256): SHA-256 of its text; a line BAD for each other text, last line END
//   kills -sums TABLE PART PARTS        every PARTS-th module of the table: module TAB SHA-256 of its text
//   kills -thin TABLE PART PARTS        (only when a table is made) the start values that are not needed are left out
// THE TABLE, one group of modules, fields divided by TAB.
//   G  name of the group  comment at the head of a text (@G group, @A first, @Z last position)  [whole]         whole: the centre polynomials are not rounded to 72 bits
//   K  first position  number of parts  own tables                 a module; then one line for each of its parts:
//   step | sol kind sign direction | box | corrections | start | factor | cuts | leaves
//   step: position less the position before (empty = 1).  sol kind sign direction: number of the solution, kind and sign of the piece of the curve, nine numbers of the direction (empty = as before).
//   box: six decimal numbers as they stand in the comment of the text (an empty one = as before).  corrections: centre and half width of the box over 2^64 are whole numbers, near to the ones of the
//   decimal numbers; here the six differences.  start: sixteen numbers, a rough zero at the centre of the box; empty = the zero of the part before.  factor of the radii: a = 9/8, b = 33/32, c = 2 (empty = as before).
//   cuts: the tree of cuts of the cube, a b c = a cut along the first, second, third axis (lower half first), . = a leaf.  leaves: divided by |, see leaf() below.
#include "write.h"
#include <filesystem>
#include <memory>
#include <set>
static vector<string> cut(const string& s, char c) { vector<string> v; size_t i = 0; for (;;) { size_t j = s.find(c, i); if (j == string::npos) { v.push_back(s.substr(i)); return v; } v.push_back(s.substr(i, j - i)); i = j + 1; } }
static double back(I128 x) { return (double)x / 18446744073709551616.; }
static string Z(const string& s) { return s[0] == '-' ? "(" + s + ")" : s; }
static string dec(vector<M64>& a) {                                    // a big number, lowest word first (it is used up), as decimal text
  vector<M64> d; size_t n = a.size(); while (n && !a[n - 1]) n--; const M64 B = 1000000000000000000ull; while (n) { U128 r = 0; for (size_t i = n; i--;) { r = r << 64 | a[i]; a[i] = (M64)(r / B); r %= B; } d.push_back((M64)r); while (n && !a[n - 1]) n--; }
  if (d.empty()) return "0"; char b[32]; snprintf(b, 32, "%llu", (unsigned long long)d.back()); string s = b; for (size_t i = d.size() - 1; i--;) { snprintf(b, 32, "%018llu", (unsigned long long)d[i]); s += b; } return s;
}
struct Part { int n, sol, sg; string kind; vector<long> dir; string box[6]; I128 pc[3], h[3]; double U[16]; bool own; int num, den; string cuts; vector<string> leaves; string x0; };
struct Rec { U128 r[16]; I128 x0[16]; int sx, wd; string T; };
static void start(const Part& p, const Prog& P, I128* x0, I128* y0) { int prec; if (!zero(P, p.pc, p.U, x0, y0, &prec)) FAIL("the zero is not found from the rough one"); }
static bool WHOLE = false;                                             // the centre polynomials with all digits (first editions); else rounded so that they fit into 72 bits
static Rec record(const Part& p, const Prog& P, Tube& T) {            // the record of the tube: radii and centre polynomials, all coefficients of a polynomial in one number
  static const Pack P6(6, 51, 71); Rec R; I128 y0[128]; start(p, P, R.x0, y0); T.use(P); T.newton(p.pc, p.h, R.x0, y0); if (!radii(T, p.num, p.den, R.r)) FAIL("no radii");
  R.sx = 0; if (!WHOLE) for (;; R.sx++) { bool g = true; for (int j = 0; j < 8 && g; j++) g = fits(P6, T.X[j].r.c, 72, R.sx) && fits(P6, T.X[j].i.c, 72, R.sx); if (g) break; if (R.sx >= NOROOM) FAIL("packing"); }
  I128 h = ((I128)1 << R.sx) >> 1; U128 m = 0; auto dg = [&](const I128* c, int i) { return ((c[i] + h) >> R.sx) << R.sx; }; for (int j = 0; j < 8; j++) for (int i = 0; i < nm[6]; i++) { U128 a = AB(dg(T.X[j].r.c, i)), b = AB(dg(T.X[j].i.c, i)); m = std::max(m, std::max(a, b)); }
  int w = 1; while (m) { w++; m >>= 1; } if (w < 2) w = 2; R.wd = w = (w + 7) / 8 * 8; R.T = "[";
  for (int j = 0; j < 16; j++) { const I128* c = j & 1 ? T.X[j / 2].i.c : T.X[j / 2].r.c; vector<M64> a((nm[6] * w + 63) / 64 + 3, 0); for (int i = 0; i < nm[6]; i++) { I128 d = dg(c, i); U128 f = 2 * AB(d) + (d < 0); int q = i * w, k = q >> 6, s = q & 63; a[k] |= (M64)f << s; U128 g = s ? f >> (64 - s) : f >> 64; a[k + 1] |= (M64)g; a[k + 2] |= (M64)(g >> 64); }
    R.T += string(j & 1 ? ", " : j ? ", (" : "(") + dec(a) + (j & 1 ? ")" : ""); } R.T += "]"; return R;
}
// a leaf: m = both lifts by the mass sign | t X Y = the two lifts | o x y = the older form.  X: m | n F | g<k> F | a F | f F ; F: N r six labels, four numbers ('=' = as before) | D sixteen numbers.
// a label: number | k:number | b/k/z/n/f/windows ; a window: place,four numbers (empty = as before); place: * = 4 times the one before and 3, else the difference; ! in front = the other flag
struct Words { vector<string> w; size_t i = 0; const string& next() { if (i >= w.size()) FAIL("leaf ends early"); return w[i++]; } };
static string label(const string& s) {
  if (s.find('/') == string::npos) { size_t c = s.find(':'); return c == string::npos ? "lnS 4 " + s : "lnS " + s.substr(0, c) + " " + s.substr(c + 1); } auto v = cut(s, '/'); if (v.size() != 6) FAIL("label");
  bool f = v[4] == "t", g = f; long x = atol(v[3].c_str()); string q[4], o = ".n ⟨" + v[0] + ", " + Z(v[1]) + ", " + Z(v[2]) + ", " + v[3] + ", " + (f ? "true" : "false") + ", ["; bool first = true;
  for (string w : cut(v[5], ';')) { string p = w; if (w.find(',') != string::npos) { g = f; if (w[0] == '!') { g = !f; w = w.substr(1); } auto r = cut(w, ','); if (r.size() != 5) FAIL("window"); p = r[0]; for (int i = 0; i < 4; i++) if (!r[i + 1].empty()) q[i] = r[i + 1]; }
    x = p == "*" ? 4 * x + 3 : x + atol(p.c_str()); o += string(first ? "" : ", ") + "⟨" + std::to_string(x) + ", " + (g ? "true" : "false") + ", " + Z(q[0]) + ", " + Z(q[1]) + ", " + Z(q[2]) + ", " + Z(q[3]) + "⟩"; first = false; }
  return o + "]⟩";
}
static string form(Words& t, string* d) {
  string k = t.next(); if (k == "N") { string s = "(mkFn " + t.next() + " ["; for (int i = 0; i < 6; i++) s += (i ? ", " : "") + label(t.next()); s += "]"; string x = t.next(); if (x != "=") { d[0] = x; for (int i = 1; i < 4; i++) d[i] = t.next(); } for (int i = 0; i < 4; i++) s += " " + Z(d[i]); return s + ")"; }
  if (k != "D") FAIL("leaf"); string v[16]; for (auto& x : v) x = Z(t.next()); string s = "(mkFd " + v[0] + " " + v[1] + " ["; for (int i = 2; i < 8; i++) s += (i > 2 ? ", " : "") + v[i]; s += "] " + v[8] + " " + v[9] + " [" + v[10] + ", " + v[11] + "]"; for (int i = 12; i < 16; i++) s += " " + v[i]; return s + ")";
}
struct Leaf { string text, proof; vector<string> lists; };             // proof: that the lists named in a leaf are the programs; lists: the files with these lists
static Leaf leaf(const string& w, const string& s, string* d) {        // s: name of the kind in the files with lists
  Leaf L; L.proof = "trivial"; if (w == "m") { L.text = ".old (.mm)"; return L; } Words t{cut(w, ' ')}; string k = t.next(), x[2];
  if (k == "o") { for (int i = 0; i < 2; i++) { if (t.w.at(t.i) == "-") { t.i++; x[i] = "none"; } else x[i] = "some " + form(t, d); } L.text = ".old (.two (" + x[0] + ") (" + x[1] + "))"; }
  else { if (k != "t") FAIL("leaf"); string pr[2] = {"trivial", "trivial"}; for (int i = 0; i < 2; i++) { string a = t.next(); const char* l = i ? "f" : "t"; if (a == "m") x[i] = ".m"; else if (a == "f" || a == "n") x[i] = "." + a + " " + form(t, d); else if (a == "a") { x[i] = string(".g .a gA") + l + " " + form(t, d); pr[i] = string("gA") + l + "_ok"; }
      else { if (a[0] != 'g') FAIL("leaf"); string q = "Q12G.g" + a.substr(1) + s; x[i] = ".g (.d " + a.substr(1) + ") " + q + l + " " + form(t, d); pr[i] = q + l + "_ok"; L.lists.push_back("Q12G." + s); } }
    L.text = ".two (" + x[0] + ") (" + x[1] + ")"; L.proof = "(And.intro " + pr[0] + " " + pr[1] + ")"; }
  if (t.i != t.w.size()) FAIL("leaf too long"); return L;
}
struct Box { I128 m[3], h[3]; }; struct Tree { string text; vector<Box> box; vector<string> path; };
static void walk(const string& c, size_t& i, Box b, const string& path, Tree& t) {
  if (i >= c.size()) FAIL("cuts"); char a = c[i++]; if (a == '.') { t.text += "(.lf " + std::to_string(t.box.size()) + ")"; t.box.push_back(b); t.path.push_back(path); return; } int k = a - 'a'; if (k < 0 || k > 2) FAIL("cuts");
  t.text += "(.nd " + std::to_string(k) + " "; Box l = b, r = b; l.h[k] = r.h[k] = b.h[k] / 2; l.m[k] -= b.h[k] / 2; r.m[k] += b.h[k] / 2; walk(c, i, l, path + a, t); t.text += " "; walk(c, i, r, path + (char)(a - 32), t); t.text += ")";
}
static string boxt(const Box& b) { string s = "⟨"; for (int i = 0; i < 3; i++) s += (i ? ", " : "") + lit(b.m[i]) + ", " + sdec(b.h[i]); return s + "⟩"; }
static void name(const string& path, string& nm, string& w) { string b[3]; for (char c : path) b[(c | 32) - 'a'] += c < 'a' ? '1' : '0'; nm = "x" + b[0] + "y" + b[1] + "z" + b[2]; w = ""; for (int i = 0; i < 3; i++) for (char c : b[i]) w += (char)((c == '1' ? 'A' : 'a') + i); }
struct Module { string mod, first, own; vector<Part> p; };
static string text(const Module& M, const string& head, Tube& T, std::map<string, Prog>& PR) {
  std::set<string> own, lists; for (auto& x : cut(M.own, ',')) if (!x.empty()) own.insert(x); std::map<string, string> tab; string body, ax, last; double U0[16];
  for (auto& q : M.p) {
    Part p = q; if (!p.own) memcpy(p.U, U0, sizeof U0);                  // the start: the zero of the box before
    string key = p.kind + std::to_string(p.sg); for (long q : p.dir) key += "," + std::to_string(q); auto it = PR.find(key); if (it == PR.end()) it = PR.emplace(key, make_prog(p.kind, p.sg, p.dir)).first; Rec R; try { R = record(p, it->second, T); } catch (std::exception& e) { FAIL("position " + std::to_string(p.n) + ": " + e.what()); } for (int j = 0; j < 16; j++) U0[j] = back(R.x0[j]);
    string s = p.kind == "A" || p.kind == "B" ? p.kind : p.kind + (p.sg > 0 ? "p" : "m"), K = p.kind == "A" || p.kind == "B" ? "." + p.kind : "(." + p.kind + (p.sg > 0 ? " true)" : " false)"), n = "r" + std::to_string(p.n), nc = "noncomputable def " + n; auto U = [](U128 v) { return udec(v); };
    Tree t; size_t i = 0; Box c; for (int k = 0; k < 3; k++) { c.m[k] = 0; c.h[k] = (I128)1 << 64; } walk(p.cuts, i, c, "", t); if (i != p.cuts.size() || t.box.size() != p.leaves.size()) FAIL("cuts and leaves"); vector<Leaf> L; string d[4]; for (auto& w : p.leaves) { L.push_back(leaf(w, s, d)); for (auto& x : L.back().lists) lists.insert(x); }
    vector<string> nm; for (auto& x : t.path) { string a, b; name(x, a, b); tab[a] = b; nm.push_back((own.count(a) ? "" : "TB.") + a); } string dir; for (long q : p.dir) dir += (dir.empty() ? "" : ", ") + Z(std::to_string(q)); string bx; for (auto& x : p.box) bx += (bx.empty() ? "" : ", ") + x;
    body += "/-! line " + std::to_string(p.n) + ", solution " + std::to_string(p.sol) + ", kind " + p.kind + ", sign " + (p.sg > 0 ? "+1" : "-1") + ", box [" + bx + "], pieces " + std::to_string(L.size()) + " -/\n" + nc + "_pc : List ℤ := " + list(p.pc, 3, lit) + "\n" + nc + "_h : List ℤ := " + list(p.h, 3, lit) + "\n" + nc + "_rR : List ℕ := " + list(R.r, 8, U) + "\n" + nc + "_rI : List ℕ := " + list(R.r + 8, 8, U) + "\n";
    body += nc + "_T : RecD := ⟨" + n + "_pc, " + n + "_h, " + n + "_rR, " + n + "_rI, " + std::to_string(R.wd) + ", " + R.T + "⟩\ndef " + n + "_d : P55S.Bd := ⟨" + dir + "⟩\n" + nc + "_ls : List Lg := ["; for (size_t k = 0; k < L.size(); k++) body += (k ? ",\n  " : "") + L[k].text; body += "]\n" + nc + "_c : Ct := " + t.text.substr(1, t.text.size() - 2) + "\n"; string bs, an, cl;
    for (size_t k = 0; k < L.size(); k++) { string kk = std::to_string(k), b = boxt(t.box[k]); body += "theorem " + n + "_p" + kk + " : LeafBd " + n + "_T " + n + "_d " + K + " (" + n + "_ls.getD " + kk + " (.old .mm)) " + b + " := leafBd_of (L := " + nm[k] + ") G" + s + "_ok rfl " + nm[k] + "_ok " + L[k].proof + " (by decide +kernel)\n"; bs += (k ? ", (" : "(") + kk + ", " + b + ")"; an += "And.intro " + n + "_p" + kk + " ("; cl += ")"; }
    body += nc + "_bs : List (ℕ × Bx) := [" + bs + "]\ntheorem " + n + "_ts : TreeBd " + n + "_T " + n + "_d " + K + " " + n + "_ls " + n + "_c := treeBd_of " + n + "_bs (by decide +kernel) (" + an + "trivial" + cl + ")\n\n"; ax += "#print axioms " + M.mod + "." + n + "_ts\n"; last = std::to_string(p.n); }
  string o = "import P55E.ProgsV2\nimport Q12R.PowV2\nimport P55S.KillEvalV1\n"; for (auto& x : lists) o += "import " + x + "\n"; for (auto& x : tab) if (!own.count(x.first)) o += "import Q12R.TB." + x.first + "\n"; string hd = head; rep(hd, "@G", cut(M.mod, '.')[1]); rep(hd, "@A", M.first); rep(hd, "@Z", last);
  o += "\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n" + hd + "\n\nnamespace " + M.mod + "\n\nnoncomputable section\n\nopen MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E Q12R P55S\n\n"; for (auto& x : tab) if (own.count(x.first)) o += "mktab " + x.first + " \"" + x.second + "\"\n"; return o + "\n" + body + "end\n\nend " + M.mod + "\n\n" + ax;
}
struct Reader {                                                       // the table, line by line
  std::ifstream f; string l, pre, head; bool have = false; vector<string> raw; explicit Reader(const string& n) : f(n) { if (!f) FAIL("no table " + n); have = (bool)getline(f, l); if (!have || l.compare(0, 2, "G\t")) FAIL("first line of the table"); auto v = cut(l, '\t'); pre = v.at(1); head = v.at(2); WHOLE = v.size() > 3 && v[3] == "whole"; rep(head, "\\n", "\n"); have = (bool)getline(f, l); }
  bool next(Module& M) {
    if (!have) return false; auto v = cut(l, '\t'); if (v[0] == "E") return false; if (v[0] != "K") FAIL("form of the line " + l.substr(0, 60)); M.first = v.at(1); M.mod = pre + ".K" + v[1]; M.own = v.size() > 3 ? v[3] : ""; int k = atoi(v.at(2).c_str()), n = atoi(v[1].c_str()) - 1; M.p.clear(); raw.clear(); raw.push_back(l); Part q; bool first = true;
    for (int i = 0; i < k; i++) { if (!getline(f, l)) FAIL("table ends early"); raw.push_back(l); auto c = cut(l, '\t'); if (c.size() < 8) FAIL("form of a part"); n += c[0].empty() ? 1 : atoi(c[0].c_str()); q.n = n; if (!c[1].empty()) { auto a = cut(c[1], ' '); q.sol = atoi(a.at(0).c_str()); q.kind = a.at(1); q.sg = atoi(a.at(2).c_str()); q.dir.clear(); for (size_t j = 3; j < a.size(); j++) q.dir.push_back(atol(a[j].c_str())); if (q.dir.size() != 9) FAIL("direction"); } else if (first) FAIL("first part");
      auto b = cut(c[2], ' '), e = cut(c[3], ' '); for (int j = 0; j < 6; j++) if (!b.at(j).empty()) q.box[j] = b[j]; for (int j = 0; j < 3; j++) { Q lo = strtod(q.box[2 * j].c_str(), 0), hi = strtod(q.box[2 * j + 1].c_str(), 0); q.pc[j] = (I128)rintq(scalbnq(lo + hi, 63)) + atol(e.at(j).c_str()); q.h[j] = (I128)ceilq(scalbnq(hi - lo, 63)) + atol(e.at(3 + j).c_str()); }
      q.own = !c[4].empty(); if (q.own) { auto u = cut(c[4], ' '); for (int j = 0; j < 16; j++) q.U[j] = strtod(u.at(j).c_str(), 0); } else if (first) FAIL("first part"); if (!c[5].empty()) { q.num = c[5] == "a" ? 9 : c[5] == "b" ? 33 : 2; q.den = c[5] == "a" ? 8 : c[5] == "b" ? 32 : 1; } else if (first) FAIL("first part"); q.cuts = c[6]; q.leaves = cut(c[7], '|'); q.x0 = c.size() > 8 ? c[8] : ""; M.p.push_back(q); first = false; }
    have = (bool)getline(f, l); if (!have) FAIL("the last line of the table is missing"); return true;
  }
};
int main(int argc, char** a) {
  try {
    if (argc == 3) { Reader R(a[1]); Module M; std::unique_ptr<Tube> T(new Tube); std::map<string, Prog> P; while (R.next(M)) if (M.mod == a[2]) { string t = text(M, R.head, *T, P); fwrite(t.data(), 1, t.size(), stdout); return 0; } fprintf(stderr, "no module %s in %s\n", a[2], a[1]); return 1; }
    if (argc == 6 && string(a[1]) == "-check") {
      std::map<string, string> S; { std::ifstream f(a[3]); string l; while (getline(f, l)) { auto v = cut(l, '\t'); S[v[0]] = v.at(1).substr(0, 64); } } int part = atoi(a[4]), parts = atoi(a[5]); Reader R(a[2]); Module M; std::unique_ptr<Tube> T(new Tube); std::map<string, Prog> P; long n = 0, k = 0, ok = 0, bad = 0;
      while (R.next(M)) { if (!S.count(M.mod) || k++ % parts != part) continue; n++; string why; try { string t = text(M, R.head, *T, P), s = sha256(t); if (S[M.mod] != s) why = "another text " + s; } catch (std::exception& e) { why = e.what(); } if (why.empty()) ok++; else { bad++; printf("BAD\t%s\t%s\n", M.mod.c_str(), why.c_str()); fflush(stdout); } }
      printf("END\t%s\t%d of %d\tmodules %ld\tsame %ld\tbad %ld\n", a[2], part, parts, n, ok, bad); return 0; }
    if (argc == 5 && string(a[1]) == "-sums") {
      int part = atoi(a[3]), parts = atoi(a[4]); Reader R(a[2]); Module M; std::unique_ptr<Tube> T(new Tube); std::map<string, Prog> P; long k = 0; while (R.next(M)) { if (k++ % parts != part) continue; printf("%s\t%s\n", M.mod.c_str(), sha256(text(M, R.head, *T, P)).c_str()); } return 0; }
    if (argc == 7 && string(a[1]) == "-write") {
      std::set<string> S; { std::ifstream f(a[3]); string l; while (getline(f, l)) S.insert(cut(l, '\t')[0]); } int part = atoi(a[5]), parts = atoi(a[6]); Reader R(a[2]); Module M; std::unique_ptr<Tube> T(new Tube); std::map<string, Prog> P; long k = 0;
      while (R.next(M)) { if (!S.count(M.mod) || k++ % parts != part) continue; string t = text(M, R.head, *T, P), o = a[4]; for (auto& d : cut(M.mod, '.')) { std::filesystem::create_directory(o); o += "/" + d; } std::ofstream f(o + ".lean", std::ios::binary); f.write(t.data(), t.size()); if (!f) FAIL("cannot write " + o); }
      return 0; }
    if (argc == 5 && string(a[1]) == "-thin") {                       // the ninth field of a part (only here): the constant terms of the centre polynomials, which are the zero but for the last digits
      int part = atoi(a[3]), parts = atoi(a[4]); Reader R(a[2]); Module M; std::map<string, Prog> P; long k = 0, own = 0, all = 0, bad = 0;
      while (R.next(M)) { if (k++ % parts != part) continue; string o = R.raw[0] + "\n"; double U[16]; for (size_t i = 0; i < M.p.size(); i++) { Part& p = M.p[i]; string key = p.kind + std::to_string(p.sg); for (long q : p.dir) key += "," + std::to_string(q); auto it = P.find(key); if (it == P.end()) it = P.emplace(key, make_prog(p.kind, p.sg, p.dir)).first;
          auto w = cut(p.x0, ' '); I128 want[16], x[16], y[128]; for (int j = 0; j < 16; j++) { const string& s = w.at(j); I128 v = 0; for (char ch : s) if (ch != '-') v = v * 10 + (ch - '0'); want[j] = s[0] == '-' ? -v : v; }  auto good = [&]() { for (int j = 0; j < 16; j++) if (AB(x[j] - want[j]) > std::max(AB(want[j]), (U128)1 << 64) >> 28) return false; return true; }; bool g = false; all++; int prec;
          if (i) { try { g = zero(it->second, p.pc, U, x, y, &prec) && good(); } catch (std::exception&) {} } auto c = cut(R.raw[i + 1], '\t'); if (g) c[4] = ""; else { own++; if (!(zero(it->second, p.pc, p.U, x, y, &prec) && good())) { bad++; fprintf(stderr, "START\t%s\t%d\n", M.mod.c_str(), p.n); } } for (int j = 0; j < 16; j++) U[j] = back(want[j]); c.resize(8); for (size_t j = 0; j < 8; j++) o += (j ? "\t" : "") + c[j]; o += "\n"; }
        fputs(o.c_str(), stdout); }
      printf("E\t%ld\t%ld\t%ld\n", all, own, bad); return 0; }
  } catch (std::exception& e) { fprintf(stderr, "%s\n", e.what()); return 2; }
  fprintf(stderr, "kills TABLE MODULE  |  kills -check TABLE SUMS PART PARTS  |  kills -sums TABLE PART PARTS\n"); return 2;
}

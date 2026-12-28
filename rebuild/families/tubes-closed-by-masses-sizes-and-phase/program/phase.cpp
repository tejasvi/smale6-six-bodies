// phase.cpp : records of tubes that are closed by masses, sizes and phase, as Lean text, from a short table.
//   phase FORMS TABLE MODULE                the text of one module, to standard output
//   phase -write FORMS TABLE NAMES OUT PART PARTS   the texts of all modules named in NAMES (one a line) that stand in the table, each at OUT/<its path>.lean; every PARTS-th of them
//   phase -sums FORMS TABLE PART PARTS      every PARTS-th module of the table: module TAB SHA-256 of its text
//   phase -fit FORMS TABLE PART PARTS       (only when a table is made) which records need a rough zero of their own, with how many digits, and which factor their radii have
// THE TABLE, one group of modules, fields divided by TAB.
//   G  beginning of the names  number of digits behind it  form (FORMS)      then for each module
//   K  number  records                                                      then one line for each of its records:
//   step | kind sign | direction | centre | half widths | start | factor | window | tree
//   step: number of the record less the one before (empty = 1; the first record of a module: its number).  An empty field = as in the record before.
//   direction: nine whole numbers (- = none: an upright box).  centre, half widths: three whole numbers over 2^64 each.  start: sixteen numbers, a rough zero at the centre of the box; empty = the zero of the record before.
//   factor of the radii: a = 9/8, b = 33/32, c = 2; behind it the number of bits of a coefficient, if it is not 72.  window: four whole numbers over 2^64 (- = none).
//   tree: a T T, b T T, c T T = a cut along the first, second, third axis (lower half first); w<n>; = a box outside the window; .X X = a leaf with one test for each lift: n = none;
//   m<x>,<y>; = masses (x, y times 2^54); p<sign><n>,..; = phase, sizes with five numbers (four left out = as before); d<sign>..; s..; t<sign>..; = the other tests with their numbers; a capital letter = the later form of the same test
#include "write.h"
#include <filesystem>
#include <memory>
#include <set>
#include <unistd.h>
static vector<string> cut(const string& s, char c) { vector<string> v; size_t i = 0; for (;;) { size_t j = s.find(c, i); if (j == string::npos) { v.push_back(s.substr(i)); return v; } v.push_back(s.substr(i, j - i)); i = j + 1; } }
static I128 num(const string& s) { if (s.empty()) FAIL("a number is missing"); I128 v = 0; for (char ch : s) if (ch != '-') { if (ch < '0' || ch > '9') FAIL("form of the number " + s); v = v * 10 + (ch - '0'); } return s[0] == '-' ? -v : v; }
static string Z(const string& s) { return s[0] == '-' ? "(" + s + ")" : s; }
static string dec(vector<M64>& a) {                                    // a big number, lowest word first (it is used up), as decimal text
  vector<M64> d; size_t n = a.size(); while (n && !a[n - 1]) n--; const M64 B = 1000000000000000000ull; while (n) { U128 r = 0; for (size_t i = n; i--;) { r = r << 64 | a[i]; a[i] = (M64)(r / B); r %= B; } d.push_back((M64)r); while (n && !a[n - 1]) n--; }
  if (d.empty()) return "0"; char b[32]; snprintf(b, 32, "%llu", (unsigned long long)d.back()); string s = b; for (size_t i = d.size() - 1; i--;) { snprintf(b, 32, "%018llu", (unsigned long long)d[i]); s += b; } return s;
}
struct Part { long n; string kind; int sg; vector<long> dir; I128 pc[3], h[3]; double U[16]; bool own; char fac; int wd; string win, tree, raw; };
struct Rec { U128 r[8]; I128 x0[16]; string T; int wd; };
static bool factor(char c, int& n, int& d) { if (c == 'a') n = 9, d = 8; else if (c == 'b') n = 33, d = 32; else if (c == 'c') n = 2, d = 1; else return false; return true; }
static bool sizes(Tube& T, char fac, U128* r) { U128 q[16]; int a, b; if (!factor(fac, a, b)) FAIL("factor"); if (!radii(T, a, b, q)) return false; for (int j = 0; j < 8; j++) r[j] = std::max(q[j], q[j + 8]); return true; }
static void centre(const Tube& T, Rec& R, int w) {                            // the centre polynomials, all coefficients of one in one number: twice the size and the sign, w bits each
  U128 m = 0; for (int j = 0; j < 8; j++) for (int i = 0; i < nm[6]; i++) m = std::max(m, std::max(AB(T.X[j].r.c[i]), AB(T.X[j].i.c[i]))); int b = 1; while (m) { b++; m >>= 1; } if (b > w) FAIL("a coefficient is too long"); R.wd = w; R.T = "[";
  for (int j = 0; j < 16; j++) { const I128* c = j & 1 ? T.X[j / 2].i.c : T.X[j / 2].r.c; vector<M64> a((nm[6] * w + 63) / 64 + 3, 0); for (int i = 0; i < nm[6]; i++) { U128 f = 2 * AB(c[i]) + (c[i] < 0); int q = i * w, k = q >> 6, s = q & 63; a[k] |= (M64)(f << s); a[k + 1] |= (M64)(s ? f >> (64 - s) : f >> 64); if (s) a[k + 2] |= (M64)((f >> 64) >> (64 - s)); }
    R.T += string(j & 1 ? ", " : j ? ", (" : "(") + dec(a) + (j & 1 ? ")" : ""); } R.T += "]";
}
// ---- the tree of cuts
struct Tree { const string& s; size_t i = 0; string last[4]; bool have = false; explicit Tree(const string& t) : s(t) {}
  char ch() { if (i >= s.size()) FAIL("the tree ends early"); return s[i++]; }
  vector<string> nums() { size_t j = s.find(';', i); if (j == string::npos) FAIL("the tree ends early"); auto v = cut(s.substr(i, j - i), ','); i = j + 1; return v; }
  static string mass(const string& a) { bool n = a[0] == '-'; return string("⟨") + (n ? "true" : "false") + ", " + udec((U128)num(n ? a.substr(1) : a) << 54) + "⟩"; }
  string test() { char c = ch(); if (c == 'n') return "none"; char l = c | 32; bool old = c == l && l != 'p'; string o = old ? "(some (.old (" : "(some ("; auto v = nums();
    if (l == 'm') { if (v.size() != 2) FAIL("masses"); o += ".M " + mass(v[0]) + " " + mass(v[1]); }
    else { if (l != 's') { o += string(".") + (char)(l - 32) + (v[0][0] == '-' ? " false" : " true"); v[0] = v[0].substr(1); } else o += ".S"; if (l == 'p') { if (v.size() == 5) { for (int k = 0; k < 4; k++) last[k] = v[k + 1]; have = true; } else { if (v.size() != 1 || !have) FAIL("phase"); for (int k = 0; k < 4; k++) v.push_back(last[k]); } } else if (l != 'd' && l != 's' && l != 't') FAIL("leaf"); for (auto& x : v) o += " " + Z(x); }
    return o + (old ? ")))" : "))"); }
  string tree() { char c = ch(); if (c == '.') { string a = test(), b = test(); return "(.lf " + a + " " + b + ")"; } if (c == 'w') { auto v = nums(); return "(.wl " + v.at(0) + ")"; } if (c < 'a' || c > 'c') FAIL("tree"); string a = tree(), b = tree(); return string("(.nd ") + (char)('0' + c - 'a') + " " + a + " " + b + ")"; }
};
// ---- forms, table
struct Form { string front, back, tr, check, trw, checkw; }; static std::map<string, Form> forms(const string& f) {
  std::ifstream in(f); if (!in) FAIL("no file " + f); std::map<string, Form> R; Form* p = nullptr; string l; bool back = false;
  while (getline(in, l)) { if (l.compare(0, 3, "== ") == 0) { auto v = cut(l, '|'); p = &R[v[0].substr(3)]; p->tr = v.at(1); p->check = v.at(2); if (v.size() > 4) p->trw = v[3], p->checkw = v[4]; back = false; continue; } if (!p) continue; if (l == "@@") { back = true; continue; } (back ? p->back : p->front) += l + "\n"; } return R;
}
struct Module { string mod; vector<Part> p; };
struct Reader { std::ifstream f; string l, pre, form; size_t dig; bool have; explicit Reader(const string& n) : f(n) { if (!f) FAIL("no table " + n); if (!getline(f, l)) FAIL("the table is empty"); auto v = cut(l, '\t'); if (v[0] != "G") FAIL("first line of the table"); pre = v.at(1); dig = atoi(v.at(2).c_str()); form = v.at(3); have = (bool)getline(f, l); }
  bool next(Module& M) { if (!have) return false; auto v = cut(l, '\t'); if (v[0] == "E") return false; if (v[0] != "K") FAIL("form of the line " + l.substr(0, 60)); string n = v.at(1); while (n.size() < dig) n = "0" + n; M.mod = pre + n; M.p.clear(); int k = atoi(v.at(2).c_str()); Part q; q.n = 0; q.sg = 1; q.fac = 'a'; q.wd = 72;
    for (int i = 0; i < k; i++) { if (!getline(f, l)) FAIL("the table ends early"); auto c = cut(l, '\t'); if (c.size() != 9) FAIL("form of a record"); q.raw = l; q.n = i ? q.n + (c[0].empty() ? 1 : atol(c[0].c_str())) : atol(c[0].c_str()); if (!c[1].empty()) { q.kind = c[1].substr(0, c[1].size() - 1); q.sg = c[1].back() == '-' ? -1 : 1; } else if (!i) FAIL("first record");
      if (!c[2].empty()) { q.dir.clear(); if (c[2] != "-") for (auto& x : cut(c[2], ' ')) q.dir.push_back(atol(x.c_str())); if (!q.dir.empty() && q.dir.size() != 9) FAIL("direction"); } for (int z = 0; z < 2; z++) if (!c[3 + z].empty()) { auto a = cut(c[3 + z], ' '); if (a.size() != 3) FAIL("box"); for (int j = 0; j < 3; j++) (z ? q.h : q.pc)[j] = num(a[j]); }
      q.own = !c[5].empty(); if (q.own) { auto u = cut(c[5], ' '); if (u.size() != 16) FAIL("start"); for (int j = 0; j < 16; j++) q.U[j] = strtod(u[j].c_str(), 0); } else if (!i) FAIL("first record"); if (!c[6].empty()) { q.fac = c[6][0]; q.wd = c[6].size() > 1 ? atoi(c[6].c_str() + 1) : 72; } if (!c[7].empty()) q.win = c[7]; else if (!i) FAIL("window"); q.tree = c[8]; M.p.push_back(q); }
    have = (bool)getline(f, l); if (!have) FAIL("the last line of the table is missing"); return true; }
};
struct Press { std::unique_ptr<Tube> T{new Tube}; std::map<string, Prog> P;
  const Prog& prog(const Part& p) { string k = p.kind + (p.sg > 0 ? "+" : "-"); for (long x : p.dir) k += " " + std::to_string(x); auto i = P.find(k); if (i == P.end()) i = P.emplace(k, make_prog(p.kind, p.sg, p.dir)).first; return i->second; }
  void newton(const Part& p, const double* U, Rec& R) { I128 y0[128]; int prec; const Prog& G = prog(p); if (!zero(G, p.pc, U, R.x0, y0, &prec)) FAIL("the zero is not found from the rough one"); T->use(G); T->newton(p.pc, p.h, R.x0, y0); }
};
static string text(const Module& M, const Form& F, Press& K) {
  string o = F.front, ax; double U[16]; rep(o, "@M", M.mod); { size_t i = M.mod.find('.'), j = M.mod.find('.', i + 1); rep(o, "@S", M.mod.substr(i + 1, j - i - 1)); }
  for (size_t i = 0; i < M.p.size(); i++) { const Part& p = M.p[i]; Rec R; if (p.own) memcpy(U, p.U, sizeof U); try { K.newton(p, U, R); } catch (std::exception& e) { FAIL(M.mod + " " + std::to_string(p.n) + ": " + e.what()); } if (!sizes(*K.T, p.fac, R.r)) FAIL(M.mod + ": no radii"); centre(*K.T, R, p.wd); for (int j = 0; j < 16; j++) U[j] = (double)R.x0[j] / 18446744073709551616.;
    string n = std::to_string(p.n), k = "." + p.kind + (p.kind == "A" || p.kind == "B" ? "" : p.sg > 0 ? " true" : " false"), r = list(R.r, 8, [](U128 v) { return udec(v); }); bool w = p.win != "-"; Tree t(p.tree); string tx = t.tree(); if (t.i != p.tree.size()) FAIL(M.mod + ": tree too long");
    o += string(i ? "\n" : "") + "def r" + n + " : Rc := ⟨" + k + ", " + list(p.pc, 3, lit) + ", " + list(p.h, 3, lit) + ", " + r + ", " + r + ", " + std::to_string(R.wd) + ", " + R.T + "⟩\n"; string a;
    if (!p.dir.empty()) { o += "def d" + n + " : P55S.Bd := ⟨"; for (int j = 0; j < 9; j++) o += (j ? ", " : "") + std::to_string(p.dir[j]); o += "⟩\n"; a += "d" + n + " "; } if (w) { auto v = cut(p.win, ' '); o += "def w" + n + " : EKPS.Win := ⟨"; for (size_t j = 0; j < v.size(); j++) o += (j ? ", " : "") + v[j]; o += "⟩\n"; a += "w" + n + " "; }
    o += "def t" + n + " : " + (w ? F.trw : F.tr) + " := " + tx + "\ntheorem c" + n + " : " + (w ? F.checkw : F.check) + " " + a + "r" + n + " t" + n + " = true := by decide +kernel\n"; ax += "#print axioms " + M.mod + ".c" + n + "\n"; }
  string b = F.back; rep(b, "@M", M.mod); rep(b, "@A\n", ax); return o + b;
}
int main(int argc, char** a) {
  try {
    if (argc == 4) { auto F = forms(a[1]); Reader R(a[2]); Module M; Press K; while (R.next(M)) if (M.mod == a[3]) { string t = text(M, F.at(R.form), K); fwrite(t.data(), 1, t.size(), stdout); return 0; } fprintf(stderr, "no module %s in this table\n", a[3]); return 2; }
    if (argc == 6 && string(a[1]) == "-sums") { auto F = forms(a[2]); int part = atoi(a[4]), parts = atoi(a[5]); Reader R(a[3]); Module M; Press K; long k = 0; while (R.next(M)) { if (k++ % parts != part) continue; printf("%s\t%s\n", M.mod.c_str(), sha256(text(M, F.at(R.form), K)).c_str()); } return 0; }
    if (argc == 8 && string(a[1]) == "-write") { int part = atoi(a[6]), parts = atoi(a[7]); long k = 0; auto F = forms(a[2]); std::set<string> S; { std::ifstream f(a[4]); string l; while (getline(f, l)) S.insert(cut(l, '\t')[0]); } Reader R(a[3]); Module M; Press K;
      while (R.next(M)) { if (!S.count(M.mod) || k++ % parts != part) continue; string t = text(M, F.at(R.form), K), o = a[5]; for (auto& d : cut(M.mod, '.')) { std::filesystem::create_directories(o); o += "/" + d; } o += ".lean"; string q = o + "." + std::to_string(getpid()); { std::ofstream f(q, std::ios::binary); f << t; if (!f) FAIL("cannot write " + o); } std::filesystem::rename(q, o); } return 0; }
    if (argc == 6 && string(a[1]) == "-fit") {                         // here the start field holds the sixteen constant terms, whole numbers over 2^64, the factor field the eight radii and the width with blanks
      int part = atoi(a[4]), parts = atoi(a[5]); Reader R(a[3]); Module M; Press K; long k = 0, all = 0, own = 0, bad = 0, dg = 0;
      while (R.next(M)) { if (k++ % parts != part) continue; double U[16]; string o = "K\t" + M.mod.substr(R.pre.size()) + "\t" + std::to_string(M.p.size()) + "\n"; bool ok = true; string lf;
        for (size_t i = 0; i < M.p.size(); i++) { Part& p = M.p[i]; auto c = cut(p.raw, '\t'); auto x = cut(c[5], ' '), rr = cut(c[6], ' '); I128 want[16]; for (int j = 0; j < 16; j++) want[j] = num(x.at(j)); Rec q; all++; auto good = [&](const double* u) { try { K.newton(p, u, q); } catch (std::exception&) { return false; } for (int j = 0; j < 8; j++) if (K.T->X[j].r.c[0] != want[2 * j] || K.T->X[j].i.c[0] != want[2 * j + 1]) return false; return true; };
          bool g = i && good(U); if (g) c[5] = ""; else { own++; int d = 3; for (; d <= 17 && !g; d += d < 8 ? 1 : 3) { double u[16]; c[5] = ""; for (int j = 0; j < 16; j++) { char b[40]; snprintf(b, 40, "%.*g", d, (double)want[j] / 18446744073709551616.); u[j] = strtod(b, 0); c[5] += (j ? " " : "") + string(b); } g = good(u); if (g) dg += d; } }
          if (!g) { bad++; ok = false; fprintf(stderr, "%s %ld no zero\n", M.mod.c_str(), p.n); break; } bool f = false; for (char z : {'a', 'b', 'c'}) { try { if (sizes(*K.T, z, q.r)) { bool e = true; for (int j = 0; j < 8 && e; j++) e = q.r[j] == (U128)num(rr.at(j)); if (e) { f = true; string s = string(1, z) + (rr.at(8) == "72" ? "" : rr[8]); c[6] = lf == s ? "" : s; lf = s; break; } } } catch (std::exception&) {} }
          if (!f) { bad++; ok = false; fprintf(stderr, "%s %ld radii\n", M.mod.c_str(), p.n); break; } for (int j = 0; j < 16; j++) U[j] = (double)q.x0[j] / 18446744073709551616.; for (size_t j = 0; j < c.size(); j++) o += (j ? "\t" : "") + c[j]; o += "\n"; }
        if (ok) fputs(o.c_str(), stdout); }
      printf("E\t%ld\t%ld\t%ld\t%ld\n", all, own, bad, dg); return 0; }
  } catch (std::exception& e) { fprintf(stderr, "%s\n", e.what()); return 2; }
  fprintf(stderr, "phase FORMS TABLE MODULE  |  phase -write FORMS TABLE NAMES OUT PART PARTS  |  phase -sums FORMS TABLE PART PARTS\n"); return 2;
}

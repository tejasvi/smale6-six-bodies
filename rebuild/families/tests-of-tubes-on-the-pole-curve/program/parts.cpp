// parts.cpp : the tests of tubes in parts (packages P55Qp, P55Qd, P55K) as Lean text, from a short table.
//   parts KIT TABLE MODULE                   the text of one module, to standard output
//   parts -write KIT TABLE NAMES OUT PART PARTS   the texts of all modules named in NAMES (one a line) that stand in the table, each at OUT/<its path>.lean; every PARTS-th of them
//   parts -sums KIT TABLE PART PARTS          every PARTS-th module of the table: module TAB SHA-256 of its text
//   parts -check KIT TABLE SUMS PART PARTS    the same against SUMS (module TAB sha256); a line BAD for each other text, last line END
//   parts -fit KIT TABLE PART PARTS           (only when a table is made) which start value and which factor of the radii a tube has
// KIT: the names of the boxes for which the library has a table of powers (Q12R.TB.<name>); a file makes the tables of its other boxes itself (mktab).
// THE TABLE, one group of modules, fields divided by TAB.
//   G  package  group  name of the file in the comment at the head
//   number | sol kind sign | box | corrections | start | factor | form line | cuts | leaves         one module; an empty field = as in the line before (start: the zero of the line before)
//   sol kind sign: number of the solution, kind and sign of the piece of the curve.  box: six decimal numbers as they stand in the comment of the text.  corrections: centre and half width of the box over 2^64
//   are whole numbers, near to the ones of the decimal numbers; here the six differences.  start: sixteen numbers, a rough zero at the centre of the box.  factor of the radii: a = 9/8, b = 33/32, c = 2.
//   form line: the form of the text (b, n, h, H by the leaves, d, e, see text()) and the line number in the comment.
//   For the forms d and e (a tube next to p = 0, one test for the distance to the limit point) the box is given by whole numbers, centre and half width over 2^64 along each axis, cuts = the three last arguments
//   of the test, no leaves.  P55K has several boxes in a module, one line each: the first one has the form k and the number of boxes in place of the line number, the others have + there.
//   cuts: the tree of cuts of the cube, a b c = a cut along the first, second, third axis (lower half first), . = a leaf.  leaves: divided by |, see leaf() below.
#include "write.h"
#include <filesystem>
#include <functional>
#include <memory>
#include <set>
static vector<string> cut(const string& s, char c) { vector<string> v; size_t i = 0; for (;;) { size_t j = s.find(c, i); if (j == string::npos) { v.push_back(s.substr(i)); return v; } v.push_back(s.substr(i, j - i)); i = j + 1; } }
static I128 num(const string& s) { I128 v = 0; for (char ch : s) if (ch != '-') v = v * 10 + (ch - '0'); return s[0] == '-' ? -v : v; }
static double back(I128 x) { return (double)x / 18446744073709551616.; }
static string Z(const string& s) { return s[0] == '-' ? "(" + s + ")" : s; }
static string dec(vector<M64>& a) {                                    // a big number, lowest word first (it is used up), as decimal text
  vector<M64> d; size_t n = a.size(); while (n && !a[n - 1]) n--; const M64 B = 1000000000000000000ull; while (n) { U128 r = 0; for (size_t i = n; i--;) { r = r << 64 | a[i]; a[i] = (M64)(r / B); r %= B; } d.push_back((M64)r); while (n && !a[n - 1]) n--; }
  if (d.empty()) return "0"; char b[32]; snprintf(b, 32, "%llu", (unsigned long long)d.back()); string s = b; for (size_t i = d.size() - 1; i--;) { snprintf(b, 32, "%018llu", (unsigned long long)d[i]); s += b; } return s;
}
struct Part { int n = 0, sol = 0, sg = 0; string kind; string box[6]; I128 pc[3], h[3]; double U[16]; bool own = false; char fac = 'a', form = 'b'; string line, cuts; vector<string> leaves, raw; };
struct Rec { U128 r[16]; I128 x0[16], y0[128]; int wd; string T; };
typedef vector<Part> Unit;                                            // the boxes of one module: one, or in P55K several
static void factor(char c, int& n, int& d) { if (c == 'a') n = 9, d = 8; else if (c == 'b') n = 33, d = 32; else if (c == 'c') n = 2, d = 1; else FAIL("factor"); }
static void centre(Tube& T, Rec& R) {                                  // the centre polynomials, rounded so that they fit into 72 bits, all coefficients of a polynomial in one number
  static const Pack P6(6, 51, 71); int sx = 0; for (;; sx++) { bool g = true; for (int j = 0; j < 8 && g; j++) g = fits(P6, T.X[j].r.c, 72, sx) && fits(P6, T.X[j].i.c, 72, sx); if (g) break; if (sx >= NOROOM) FAIL("packing"); }
  I128 h = ((I128)1 << sx) >> 1; U128 m = 0; auto dg = [&](const I128* c, int i) { return ((c[i] + h) >> sx) << sx; }; for (int j = 0; j < 8; j++) for (int i = 0; i < nm[6]; i++) { U128 a = AB(dg(T.X[j].r.c, i)), b = AB(dg(T.X[j].i.c, i)); m = std::max(m, std::max(a, b)); }
  int w = 1; while (m) { w++; m >>= 1; } if (w < 2) w = 2; R.wd = w = (w + 7) / 8 * 8; R.T = "[";
  for (int j = 0; j < 16; j++) { const I128* c = j & 1 ? T.X[j / 2].i.c : T.X[j / 2].r.c; vector<M64> a((nm[6] * w + 63) / 64 + 3, 0); for (int i = 0; i < nm[6]; i++) { I128 d = dg(c, i); U128 f = 2 * AB(d) + (d < 0); int q = i * w, k = q >> 6, s = q & 63; a[k] |= (M64)f << s; U128 g = s ? f >> (64 - s) : f >> 64; a[k + 1] |= (M64)g; a[k + 2] |= (M64)(g >> 64); }
    R.T += string(j & 1 ? ", " : j ? ", (" : "(") + dec(a) + (j & 1 ? ")" : ""); } R.T += "]";
}
static Rec record(const Part& p, const Prog& P, Tube& T) { Rec R; int prec, a, b; if (!zero(P, p.pc, p.U, R.x0, R.y0, &prec)) FAIL("the zero is not found from the rough one"); T.use(P); T.newton(p.pc, p.h, R.x0, R.y0); factor(p.fac, a, b); if (!radii(T, a, b, R.r)) FAIL("no radii"); centre(T, R); return R; }
// a leaf: m = both lifts by the mass sign | t X Y = the two lifts | o x y = the older form, x: - or F.  X: m | n F | h F | a F | f F ;  F: N r six labels W | d r six numbers W | D sixteen numbers but the last four, W ;  W: four numbers, or = as before in the same file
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
  string k = t.next(), s; if (k == "N") { s = "(mkFn " + t.next() + " ["; for (int i = 0; i < 6; i++) s += (i ? ", " : "") + label(t.next()); s += "]"; }
  else if (k == "d" || k == "D") { string a = k == "D" ? t.next() : "4"; s = "(mkFd " + a + " " + t.next() + " ["; for (int i = 0; i < 6; i++) s += (i ? ", " : "") + Z(t.next()); string e[4] = {"1", "0", "0", "0"}; if (k == "D") for (auto& x : e) x = Z(t.next()); s += "] " + e[0] + " " + e[1] + " [" + e[2] + ", " + e[3] + "]"; }
  else FAIL("leaf"); string x = t.next(); if (x != "=") { d[0] = x; for (int i = 1; i < 4; i++) d[i] = t.next(); } for (int i = 0; i < 4; i++) s += " " + Z(d[i]); return s + ")";
}
struct Leaf { string text, proof; };                                   // proof: that the lists named in a leaf are the programs
static Leaf leaf(const string& w, bool old, string* d) {
  Leaf L; L.proof = "trivial"; if (w == "m") { L.text = old ? ".mm" : ".old (.mm)"; return L; } Words t{cut(w, ' ')}; string k = t.next(), x[2];
  if (k == "o") { for (int i = 0; i < 2; i++) { if (t.w.at(t.i) == "-") { t.i++; x[i] = "none"; } else x[i] = "some " + form(t, d); } L.text = ".two (" + x[0] + ") (" + x[1] + ")"; if (!old) L.text = ".old (" + L.text + ")"; }
  else { if (k != "t") FAIL("leaf"); string pr[2] = {"trivial", "trivial"}; for (int i = 0; i < 2; i++) { string a = t.next(), l = i ? "f" : "t"; if (a == "m") x[i] = ".m"; else if (a == "f" || a == "n") x[i] = "." + a + " " + form(t, d); else if (a == "a" || a == "h") { string q = (a == "a" ? "gA" : "hA") + l; x[i] = (a == "a" ? ".g .a " : ".h ") + q + " " + form(t, d); pr[i] = q + "_ok"; } else FAIL("leaf"); }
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
struct Table { string pack, group, file; std::set<string> kit; string mod(const Unit& u) const { return pack + "." + group + ".K" + std::to_string(u[0].n); } };
static string text_k(const Table& B, const Unit& u, const vector<Rec>& V) {       // P55K: several boxes, the start of the Newton steps written out, all boxes with the tests in the first form
  string M = B.mod(u), o = "import P55E.ProgsV2\nimport Q12R.EvalV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n/-! written by emit_kill_v2.py (q012Seam1): core slab " + B.group.substr(1) + ", pole curve, records of t11b2b, lines " + std::to_string(u[0].n) + " .. " + std::to_string(u.back().n) + ": the kernel tests that no gauge end lies over either lift of any zero of the tube (meaning: Q12R.kill_of); cuts by r3a3Lean2 -/\n\nnamespace " + M + "\n\nnoncomputable section\n\nopen MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E Q12R\n\n", ax; auto U = [](U128 v) { return udec(v); };
  for (size_t q = 0; q < u.size(); q++) {
    const Part& p = u[q]; const Rec& R = V[q]; bool ab = p.kind == "A" || p.kind == "B"; string N = std::to_string(p.n), n = "r" + N, nc = "noncomputable def " + n, K = ab ? "." + p.kind : "(." + p.kind + (p.sg > 0 ? " true)" : " false)"), s = ab ? p.kind : p.kind + (p.sg > 0 ? "p" : "m"); Tree t; size_t i = 0; Box c; for (int k = 0; k < 3; k++) { c.m[k] = 0; c.h[k] = (I128)1 << 64; } walk(p.cuts, i, c, "", t); if (i != p.cuts.size() || t.box.size() != p.leaves.size()) FAIL("cuts and leaves"); string d[4];
    o += "/-! line " + N + ", solution " + std::to_string(p.sol) + ", kind " + p.kind + ", sign " + (p.sg > 0 ? "+1" : "-1") + ", box ["; for (int k = 0; k < 3; k++) o += string(k ? ", " : "") + "['" + p.box[2 * k] + "', '" + p.box[2 * k + 1] + "']"; o += "], pieces " + std::to_string(t.box.size()) + " -/\n" + nc + "_pc : List ℤ := " + list(p.pc, 3, lit) + "\n" + nc + "_h : List ℤ := " + list(p.h, 3, lit) + "\n" + nc + "_x0 : List (ℤ × ℤ) := [";
    for (int j = 0; j < 8; j++) o += (j ? ", " : "") + pair2(R.x0 + 2 * j); o += "]\n" + nc + "_y0 : List (List (ℤ × ℤ)) := ["; for (int a = 0; a < 8; a++) { o += a ? ", [" : "["; for (int b = 0; b < 8; b++) o += (b ? ", " : "") + pair2(R.y0 + 2 * (8 * a + b)); o += "]"; } o += "]\n" + nc + "_rR : List ℕ := " + list(R.r, 8, U) + "\n" + nc + "_rI : List ℕ := " + list(R.r + 8, 8, U) + "\n";
    o += nc + "_X : List CT := (newton Ks 3 8 6 3 " + n + "_pc " + n + "_h " + n + "_x0 " + n + "_y0 prog" + s + " out" + s + ").1\n" + nc + "_T : RecD := ⟨" + n + "_pc, " + n + "_h, " + n + "_rR, " + n + "_rI, " + std::to_string(R.wd) + ", " + R.T + "⟩\n" + nc + "_ls : List Lf := ["; for (size_t k = 0; k < p.leaves.size(); k++) o += (k ? ",\n  " : "") + leaf(p.leaves[k], true, d).text; o += "]\n" + nc + "_c : Ct := " + t.text.substr(1, t.text.size() - 2) + "\ntheorem " + n + "_rec : recOK K9 K6 ts6 " + n + "_X " + n + "_T = true := by decide +kernel\n"; string bs, an;
    for (size_t k = 0; k < t.box.size(); k++) { string kk = std::to_string(k), b = boxt(t.box[k]); o += "theorem " + n + "_p" + kk + " : lfB K6 ts6 pr6 " + n + "_T " + K + " (" + n + "_ls.getD " + kk + " .mm) " + b + " = true := by decide +kernel\n"; bs += (k ? ", (" : "(") + kk + ", " + b + ")"; an += n + "_p" + kk + ", "; }
    o += "theorem " + n + "_tb : tubeB K6 ts6 pr6 " + n + "_T " + K + " " + n + "_ls " + n + "_c = true := tubeB_of [" + bs + "] (by decide +kernel) ⟨" + an + "trivial⟩\n\n"; ax += "#print axioms " + M + "." + n + "_rec\n#print axioms " + M + "." + n + "_tb\n"; }
  return o + "end\n\nend " + M + "\n\n" + ax;
}
static string text(const Table& B, const Unit& u, const vector<Rec>& V) {
  if (u[0].form == 'k') return text_k(B, u, V); const Part& p = u[0]; const Rec& R = V[0];
  string s = p.kind == "A" || p.kind == "B" ? p.kind : p.kind + (p.sg > 0 ? "p" : "m"), K = p.kind == "A" || p.kind == "B" ? "." + p.kind : "(." + p.kind + (p.sg > 0 ? " true)" : " false)"), n = "r" + std::to_string(p.n), nc = "noncomputable def " + n, N = std::to_string(p.n), M = B.mod(u), sg = p.sg > 0 ? "+1" : "-1", sol = std::to_string(p.sol); auto U = [](U128 v) { return udec(v); };
  if (p.form == 'd' || p.form == 'e') {                               // next to p = 0: one test, the distance to the limit point
    auto w = cut(p.cuts, ' '); return "import P55E.ProgsV2\nimport Q12R.PowV2\nimport Q12R.DiscE4\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! written by emit_disc_v" + string(p.form == 'd' ? "1" : "2") + ".py (q012Seam1): " + B.group + ", pole curve: finer part " + N + " of the file " + B.file + ".jsonl (record line " + p.line + ", solution " + sol + ", kind " + p.kind + ", sign " + sg + "), next to p = 0: distance to the limit point (meaning: Q12R.part_ofO with the outside sentence Q12R.OutD1) -/\n\nnamespace " + M + "\n\nnoncomputable section\n\nopen MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E Q12R\n\n"
      + nc + "_pc : List ℤ := " + list(p.pc, 3, lit) + "\n" + nc + "_h : List ℤ := " + list(p.h, 3, lit) + "\n" + nc + "_rR : List ℕ := " + list(R.r, 8, U) + "\n" + nc + "_rI : List ℕ := " + list(R.r + 8, 8, U) + "\n" + nc + "_T : RecD := ⟨" + n + "_pc, " + n + "_h, " + n + "_rR, " + n + "_rI, " + std::to_string(R.wd) + ", " + R.T + "⟩\ntheorem " + n + "_td : dscV K6 ts6 pr6 " + n + "_T " + (w.at(0) == "t" ? "true " : "false ") + (w.at(1) == "t" ? "true " : "false ") + w.at(2) + " = true := by decide +kernel\n\nend\n\nend " + M + "\n\n#print axioms " + M + "." + n + "_td\n"; }
  bool old = p.form == 'b', win = p.form == 'n'; Tree t; size_t i = 0; Box c; for (int k = 0; k < 3; k++) { c.m[k] = 0; c.h[k] = (I128)1 << 64; } walk(p.cuts, i, c, "", t); if (i != p.cuts.size() || t.box.size() != p.leaves.size()) FAIL("cuts and leaves"); vector<Leaf> L; string d[4]; for (auto& w : p.leaves) L.push_back(leaf(w, old, d));
  vector<string> nm; std::map<string, string> tab; for (auto& x : t.path) { string a, b; name(x, a, b); tab[a] = b; nm.push_back((B.kit.count(a) ? "TB." : "") + a); }
  string o = "import P55E.ProgsV2\nimport Q12R.PowV2\n"; if (!old) o += "import Q12R.CzN\nimport Q12M.CzN\n"; if (!old && !win) o += string("import Q12M.CzH\n") + (p.form == 'H' ? "import Q12R.GP2\n" : "") + "import Q12R.GP3\n"; for (auto& x : tab) if (B.kit.count(x.first)) o += "import Q12R.TB." + x.first + "\n";
  o += "\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! written by emit_part_v8.py (q012Seam1)" + string(old ? "" : ", window leaf Q12M (minkLb)") + ": " + B.group + ", pole curve: finer part " + N + " of the file " + B.file + ".jsonl (record line " + p.line + ", solution " + sol + ", kind " + p.kind + ", sign " + sg + "): the kernel tests of its tree (meaning: Q12R.part_of, part_ofQ, part_ofR, part_ofS) -/\n\nnamespace " + M + "\n\nnoncomputable section\n\nopen MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E";
  o += old ? " Q12R\n\n" : string("\nopen Q12R hiding LeafN leafN_of TubeN tubeN_of") + (win ? "" : " LeafG leafG_of TubeG tubeG_of LeafH leafH_of TubeH tubeH_of") + "\nopen Q12M\n\n"; for (auto& x : tab) if (!B.kit.count(x.first)) o += "mktab " + x.first + " \"" + x.second + "\"\n";
  o += "\n/-! line " + N + ", solution " + sol + ", kind " + p.kind + ", sign " + sg + ", box ["; for (int k = 0; k < 3; k++) o += string(k ? ", " : "") + "['" + p.box[2 * k] + "', '" + p.box[2 * k + 1] + "']"; o += "], pieces " + std::to_string(L.size()) + " -/\n" + nc + "_pc : List ℤ := " + list(p.pc, 3, lit) + "\n" + nc + "_h : List ℤ := " + list(p.h, 3, lit) + "\n" + nc + "_rR : List ℕ := " + list(R.r, 8, U) + "\n" + nc + "_rI : List ℕ := " + list(R.r + 8, 8, U) + "\n";
  o += nc + "_T : RecD := ⟨" + n + "_pc, " + n + "_h, " + n + "_rR, " + n + "_rI, " + std::to_string(R.wd) + ", " + R.T + "⟩\n" + nc + "_ls : List " + (old ? "Lf" : win ? "Ln" : "Lh") + " := ["; for (size_t k = 0; k < L.size(); k++) o += (k ? ",\n  " : "") + L[k].text; o += "]\n" + nc + "_c : Ct := " + t.text.substr(1, t.text.size() - 2) + "\n"; string bs, an, cl, e = old ? "_tb" : win ? "_tn" : "_th", l = win ? "N" : "H";
  for (size_t k = 0; k < L.size(); k++) { string kk = std::to_string(k), b = boxt(t.box[k]); o += "theorem " + n + "_p" + kk + " : " + (old ? "lfB K6 ts6 pr6 " + n + "_T " + K + " (" + n + "_ls.getD " + kk + " .mm) " + b + " = true := leaf_of" : "Leaf" + l + " " + n + "_T " + K + " (" + n + "_ls.getD " + kk + " (.old .mm)) " + b + " := leaf" + l + "_of") + " (L := " + nm[k] + ") G" + s + "_ok rfl " + nm[k] + "_ok " + (old || win ? "" : L[k].proof + " ") + "(by decide +kernel)\n"; bs += (k ? ", (" : "(") + kk + ", " + b + ")"; an += "And.intro " + n + "_p" + kk + " ("; cl += ")"; }
  return o + nc + "_bs : List (ℕ × Bx) := [" + bs + "]\ntheorem " + n + e + " : " + (old ? "tubeB K6 ts6 pr6 " : "Tube" + l + " ") + n + "_T " + K + " " + n + "_ls " + n + "_c" + (old ? " = true := tubeB_of " : " := tube" + l + "_of ") + n + "_bs (by decide +kernel) (" + an + "trivial" + cl + ")\n\nend\n\nend " + M + "\n\n#print axioms " + M + "." + n + e + "\n";
}
struct Reader {                                                       // the table, line by line
  std::ifstream f; Table B; Part q; bool first = true; explicit Reader(const string& kit, const string& n) : f(n) { std::ifstream k(kit); string x; while (k >> x) B.kit.insert(x); if (B.kit.empty()) FAIL("no names in " + kit); if (!f || !getline(f, x)) FAIL("no table " + n); auto v = cut(x, '\t'); if (v.size() != 4 || v[0] != "G") FAIL("first line of the table"); B.pack = v[1]; B.group = v[2]; B.file = v[3]; }
  bool next(Unit& u) { Part p; if (!line(p)) return false; u.assign(1, p); if (p.form == 'k') for (int i = atoi(p.line.c_str()); i > 1; i--) { if (!line(p) || p.form != 'k' || p.line != "+") FAIL("the boxes of a module"); u.push_back(p); } return true; }
  bool line(Part& p) {
    string l; if (!getline(f, l)) FAIL("the last line of the table is missing"); if (l == "E") return false; auto c = cut(l, '\t'); if (c.size() < 9) FAIL("form of the line " + l.substr(0, 60)); if (first && (c[1].empty() || c[2].empty() || c[3].empty() || c[4].empty() || c[5].empty() || c[6].empty())) FAIL("first line");
    q.n = c[0].empty() ? q.n + 1 : atoi(c[0].c_str()); if (!c[1].empty()) { auto a = cut(c[1], ' '); q.sol = atoi(a.at(0).c_str()); q.kind = a.at(1); q.sg = atoi(a.at(2).c_str()); } if (!c[2].empty()) { auto b = cut(c[2], ' '); for (int j = 0; j < 6; j++) if (!b.at(j).empty()) q.box[j] = b[j]; }
    if (!c[5].empty()) q.fac = c[5][0]; if (!c[6].empty()) { auto a = cut(c[6], ' '); if (!a[0].empty()) q.form = a[0][0]; q.line = a.at(1); } bool dist = q.form == 'd' || q.form == 'e';
    auto e = cut(c[3].empty() ? "0 0 0 0 0 0" : c[3], ' '); for (int j = 0; j < 3; j++) { if (dist) { q.pc[j] = num(q.box[2 * j]); q.h[j] = num(q.box[2 * j + 1]); continue; } Q lo = strtoflt128(q.box[2 * j].c_str(), 0), hi = strtoflt128(q.box[2 * j + 1].c_str(), 0); q.pc[j] = (I128)rintq(scalbnq(lo + hi, 63)) + atol(e.at(j).c_str()); q.h[j] = (I128)ceilq(scalbnq(hi - lo, 63)) + atol(e.at(3 + j).c_str()); }
    q.own = !c[4].empty(); if (q.own) { auto u = cut(c[4], ' '); for (int j = 0; j < 16; j++) q.U[j] = strtod(u.at(j).c_str(), 0); } q.cuts = c[7]; q.leaves = cut(c[8], '|'); q.raw = c; p = q; first = false; return true;
  }
};
struct Press { std::unique_ptr<Tube> T{new Tube}; std::map<string, Prog> P; const Prog& prog(const Part& p) { string k = p.kind + std::to_string(p.sg); auto i = P.find(k); if (i == P.end()) i = P.emplace(k, make_prog(p.kind, p.sg, {})).first; return i->second; }
  // a line without a start value begins at the zero of the line before; so of the lines that are not wanted those are kept whose zeros may still be needed
  template <class F> void all(Reader& R, F want, const std::function<void(const Unit&, const string&, const string&)>& out) {
    vector<Part> wait; Unit u; double U[16]; while (R.next(u)) {
      if (!want(u)) { for (auto& p : u) { if (p.own) wait.clear(); wait.push_back(p); } continue; } vector<Rec> V; string t, why;
      try { for (auto& p : u) { if (p.own) wait.clear(); for (auto& w : wait) { if (w.own) memcpy(U, w.U, sizeof U); I128 x[16], y[128]; int prec; if (!zero(prog(w), w.pc, U, x, y, &prec)) FAIL("the zero is not found from the rough one"); for (int j = 0; j < 16; j++) U[j] = back(x[j]); } wait.clear(); if (!p.own) memcpy(p.U, U, sizeof U); V.push_back(record(p, prog(p), *T)); for (int j = 0; j < 16; j++) U[j] = back(V.back().x0[j]); } t = text(R.B, u, V); }
      catch (std::exception& e) { why = e.what(); } out(u, t, why); }
  }
};
int main(int argc, char** a) {
  try {
    string mode = argc > 1 ? a[1] : ""; Press K;
    if (argc == 4) { Reader R(a[1], a[2]); string m = a[3]; bool done = false; K.all(R, [&](const Unit& p) { return R.B.mod(p) == m; }, [&](const Unit&, const string& t, const string& why) { if (!why.empty()) FAIL(why); fwrite(t.data(), 1, t.size(), stdout); done = true; }); if (!done) FAIL("no module " + m + " in " + a[2]); return 0; }
    if ((mode == "-sums" && argc == 6) || (mode == "-check" && argc == 7) || (mode == "-write" && argc == 8)) {
      std::map<string, string> S; if (mode != "-sums") { std::ifstream f(a[4]); string l; while (getline(f, l)) { auto v = cut(l, '\t'); S[v[0]] = v.size() > 1 ? v[1].substr(0, 64) : ""; } } int part = atoi(a[argc - 2]), parts = atoi(a[argc - 1]); Reader R(a[2], a[3]); long k = 0, ok = 0, bad = 0;
      K.all(R, [&](const Unit& p) { return (mode == "-sums" || S.count(R.B.mod(p))) && k++ % parts == part; }, [&](const Unit& p, const string& t, const string& why) {
        string m = R.B.mod(p); if (mode == "-sums") { if (!why.empty()) FAIL(m + ": " + why); printf("%s\t%s\n", m.c_str(), sha256(t).c_str()); return; } if (mode == "-check") { bool g = why.empty() && sha256(t) == S[m]; (g ? ok : bad)++; if (!g) printf("BAD\t%s\t%s\n", m.c_str(), why.empty() ? "another text" : why.c_str()); return; }
        if (!why.empty()) FAIL(m + ": " + why); string o = a[5]; for (auto& d : cut(m, '.')) { std::filesystem::create_directory(o); o += "/" + d; } std::ofstream f(o + ".lean", std::ios::binary); f.write(t.data(), t.size()); f.close(); if (!f) FAIL("cannot write " + o); });
      if (mode == "-check") printf("END\t%s\t%d of %d\tsame %ld\tother %ld\n", a[3], part, parts, ok, bad); return 0; }
    if (mode == "-fit" && argc == 6) {                                 // full lines: after the ninth field the constant terms of the centre polynomials, the first radius, the SHA-256 of the text
      int part = atoi(a[4]), parts = atoi(a[5]); Reader R(a[2], a[3]); Unit u; double U[16]; long k = 0, n = 0, own = 0, bad = 0; bool have = false;
      while (R.next(u)) { bool mine = k++ % parts == part; vector<Rec> V; string why; if (mine) n++;
        for (auto& p : u) { auto w = cut(p.raw.at(9), ' '); I128 want[16]; for (int j = 0; j < 16; j++) want[j] = num(w.at(j));
          if (mine && why.empty()) { Rec r; int prec; auto good = [&]() { for (int j = 0; j < 16; j++) if (AB(r.x0[j] - want[j]) > std::max(AB(want[j]), (U128)1 << 64) >> 28) return false; return true; }; bool g = false; if (have) { try { g = zero(K.prog(p), p.pc, U, r.x0, r.y0, &prec) && good(); } catch (std::exception&) {} }
            if (g) p.raw[4] = ""; else { own++; try { g = zero(K.prog(p), p.pc, p.U, r.x0, r.y0, &prec) && good(); } catch (std::exception&) {} }
            if (!g) why = "no zero"; else { K.T->use(K.prog(p)); K.T->newton(p.pc, p.h, r.x0, r.y0); bool f = false; for (char c : {'a', 'b', 'c'}) { int s, t; factor(c, s, t); if (radii(*K.T, s, t, r.r) && udec(r.r[0]) == p.raw.at(10)) { f = true; p.raw[5] = string(1, c); break; } } if (!f) why = "radii"; else { centre(*K.T, r); V.push_back(r); } } }
          for (int j = 0; j < 16; j++) U[j] = back(want[j]); have = true; }
        if (!mine) continue; if (why.empty() && sha256(text(R.B, u, V)) != u[0].raw.at(11)) why = "another text"; if (!why.empty()) { bad++; printf("BAD\t%s\t%s\n", R.B.mod(u).c_str(), why.c_str()); continue; }
        for (auto& p : u) { string o; for (size_t j = 0; j < 9; j++) o += (j ? "\t" : "") + p.raw[j]; puts(o.c_str()); } }
      printf("END\t%ld\t%ld\t%ld\n", n, own, bad); return 0; }
  } catch (std::exception& e) { fprintf(stderr, "%s\n", e.what()); return 2; }
  fprintf(stderr, "parts KIT TABLE MODULE  |  -write KIT TABLE NAMES OUT PART PARTS  |  -sums KIT TABLE PART PARTS  |  -check KIT TABLE SUMS PART PARTS\n"); return 2;
}

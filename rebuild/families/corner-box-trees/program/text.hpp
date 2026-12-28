// text.hpp: the form of the Lean files. A part file holds pieces of trees (one definition and one theorem a node), a summary file joins them to `boxTrees` and proves `boxTrees_ok`.
#pragma once
#include <gmp.h>
#include <memory>
#include <cstring>
#include <string>
#include <vector>
using std::string; using std::vector;
struct Node { const string *number = nullptr; std::unique_ptr<Node> ch[4]; };                                      // number: the packed number of a leaf as 64-bit words, lowest first; nullptr = a split node
struct Piece { int ti = 0; string path; std::unique_ptr<Node> t; int group = -1; };                               // tree index, path in its tree; group: number of the list in the older form
struct Section { char kind = 'P'; string box, prelude, lc, proof, m2c, h2, m3c, h3, chart; int nparts = 0; vector<Piece> pieces; vector<std::pair<int, int>> trees; vector<std::pair<int, string>> inner; };
struct Module { string name, header; vector<Section> sec; };
static inline string tname(int ti, const string &p) { char b[32]; snprintf(b, sizeof b, "s%03d_", ti); return b + p; }
struct Box4 { string a, b, c, d; };                                                                               // centre and half width in m2 and m3, as the expressions of the split lemma
static inline Box4 kid(const Box4 &x, int q) {
    string am = "(" + x.a + " - " + x.b + " / 2)", ap = "(" + x.a + " + " + x.b + " / 2)", bh = "(" + x.b + " / 2)";
    string cm = "(" + x.c + " - " + x.d + " / 2)", cp = "(" + x.c + " + " + x.d + " / 2)", dh = "(" + x.d + " / 2)";
    return Box4{(q & 1) ? ap : am, bh, (q & 2) ? cp : cm, dh}; }
static inline Box4 at(const Section &s, const string &path) { Box4 b{s.m2c, s.h2, s.m3c, s.h3}; for (size_t i = 1; i < path.size(); i++) b = kid(b, path[i] - '0'); return b; }
static void put_number(string &o, const string &words) { static mpz_t z; static bool first = true; if (first) { mpz_init(z); first = false; } mpz_import(z, words.size() / 8, -1, 8, 0, 0, words.data()); size_t n = o.size(); o.resize(n + mpz_sizeinbase(z, 10) + 2); mpz_get_str(&o[n], 10, z); o.resize(n + strlen(&o[n])); }
static void put_leaf(string &o, const Node &n) { o += "(C143ONR.LeafPack.pLeaf (nat_lit "; put_number(o, *n.number); o += "))"; }
static void put_split(string &o, const Section &s, int ti, const string &path, const Box4 &b) {
    string nm = tname(ti, path), kids, oks, bx = b.a + " " + b.b + " " + b.c + " " + b.d;
    for (int q = 0; q < 4; q++) { string k = nm + char('0' + q); kids += (q ? " " : "") + k; oks += (q ? " " : "") + k + "_ok"; }
    o += "noncomputable def " + nm + " : SheetTree := SheetTree.split " + kids + "\n";
    o += "theorem " + nm + "_ok : checkSheetTreeG " + s.lc + " " + bx + " " + nm + " = true :=\n  checkSheetTreeG_split_of_ok " + s.lc + " " + bx + " " + kids + " (by decide +kernel)\n    " + oks + " (by decide +kernel)\n"; }
static void put_tree(string &o, const Section &s, int ti, const string &path, const Node &n, const Box4 &b) {
    if (n.number) { string nm = tname(ti, path); o += "noncomputable def " + nm + " : SheetTree := "; put_leaf(o, n);
        o += "\ntheorem " + nm + "_ok : checkSheetTreeG " + s.lc + " " + b.a + " " + b.b + " " + b.c + " " + b.d + " " + nm + " = true := " + s.proof + "\n"; return; }
    for (int q = 0; q < 4; q++) put_tree(o, s, ti, path + char('0' + q), *n.ch[q], kid(b, q));
    put_split(o, s, ti, path, b); }
static string allf(const Section &s) { return "(checkSheetTreeG " + s.lc + " " + s.m2c + " " + s.h2 + " " + s.m3c + " " + s.h3 + ")"; }
static void put_chain(string &o, const vector<string> &l, const char *x) { for (size_t i = 0; i + 1 < l.size(); i++) o += l[i] + x + " ++ ("; o += l.back() + x; o.append(l.size() - 1, ')'); }
static void put_chain_ok(string &o, const vector<string> &l, const char *x) { for (size_t i = 0; i + 1 < l.size(); i++) o += "allG_append_ok _ _ _ " + l[i] + x + " ("; o += l.back() + x; o.append(l.size() - 1, ')'); }
static void put_old_part(string &o, const Section &s) { vector<string> l; char b[32]; string f = allf(s);          // the older form: lists c.. of small trees, b... of one tree, trees = their join
    for (size_t i = 0; i < s.pieces.size();) { const Piece &p = s.pieces[i];
        if (p.group >= 0) { snprintf(b, sizeof b, "c%d", p.group); o += string("noncomputable def ") + b + " : List SheetTree := [\n  "; size_t j = i; for (; j < s.pieces.size() && s.pieces[j].group == p.group; j++) { if (j > i) o += ",\n  "; put_leaf(o, *s.pieces[j].t); }
            o += "]\ntheorem " + string(b) + "_ok : (" + b + ").all " + f + " = true := by decide +kernel\n\n"; i = j; }
        else { put_tree(o, s, p.ti, "r", *p.t, at(s, "r")); snprintf(b, sizeof b, "b%03d", p.ti); string n = tname(p.ti, "r"); o += string("noncomputable def ") + b + " : List SheetTree := [" + n + "]\ntheorem " + b + "_ok : (" + b + ").all " + f + " = true :=\n  allG_cons_ok _ _ _ " + n + "_ok rfl\n\n"; i++; }
        l.push_back(b); }
    o += "noncomputable def trees : List SheetTree :=\n  "; put_chain(o, l, ""); o += "\n\ntheorem trees_ok : trees.all " + f + " = true := by\n  unfold trees\n  exact "; put_chain_ok(o, l, "_ok"); o += "\n\n#print axioms C143CORN." + s.box + ".trees_ok"; }
static void put_numbers(string &o, const Section &s) { o += "def boxChart : Nat := " + s.chart + "\ndef boxM2c : Int := " + s.m2c + "\ndef boxH2 : Int := " + s.h2 + "\ndef boxM3c : Int := " + s.m3c + "\ndef boxH3 : Int := " + s.h3 + "\n\n"; }
static void put_section(string &o, const Section &s) { string n4 = s.m2c + " " + s.h2 + " " + s.m3c + " " + s.h3; o += "namespace C143CORN." + s.box + "\n\n" + s.prelude;
    if (s.kind == 'P') { for (auto &p : s.pieces) { put_tree(o, s, p.ti, p.path, *p.t, at(s, p.path)); o += "\n"; } o += "#print axioms C143CORN." + s.box + "." + tname(s.pieces.back().ti, s.pieces.back().path) + "_ok"; }
    else if (s.kind == 'S') { put_numbers(o, s); for (auto &i : s.inner) put_split(o, s, i.first, i.second, at(s, i.second));
        o += "\nnoncomputable def boxTrees : List SheetTree := ["; bool c = false; size_t k = 0; string pr; for (auto &r : s.trees) for (int t = r.first; t <= r.second; t++, k++) { string n = tname(t, "r"); o += (c ? ", " : "") + n; c = true; pr += "allG_cons_ok _ _ _ " + n + "_ok ("; }
        o += "]\n\ntheorem boxTrees_ok : boxTrees.all " + allf(s) + " = true := by\n  unfold boxTrees\n  exact " + pr + "rfl"; o.append(k, ')'); o += "\n\n#print axioms C143CORN." + s.box + ".boxTrees_ok"; }
    else if (s.kind == 'L') o += "theorem boxTrees_ok6 : boxTrees.all (checkSheetTreeG " + s.lc + " " + n4 + ") = true :=\n  C143CORNP1.CornerLift.box_lift " + s.chart + " " + n4 + " boxTrees boxTrees_ok (by decide +kernel)\n\n#print axioms C143CORN." + s.box + ".boxTrees_ok6";
    else if (s.kind == 'p') put_old_part(o, s);
    else { put_numbers(o, s); o += "noncomputable def boxTrees : List SheetTree :=\n  "; vector<string> l; for (int k = 0; k < s.nparts; k++) l.push_back("C143CORN." + s.box + ".P" + std::to_string(k));
        put_chain(o, l, ".trees"); o += "\n\ntheorem boxTrees_ok : boxTrees.all " + allf(s) + " = true := by\n  unfold boxTrees\n  exact "; put_chain_ok(o, l, ".trees_ok"); o += "\n\n#print axioms C143CORN." + s.box + ".boxTrees_ok"; }
    o += "\n\nend C143CORN." + s.box; }
static string print_module(const Module &m) { string o = m.header; if (m.sec.empty()) return o; for (size_t i = 0; i < m.sec.size(); i++) { if (i) o += "\n\n"; put_section(o, m.sec[i]); } o += "\n"; return o; }

// expand.cpp : Lean texts out of blocks in which every long list of a certificate stands as a few numbers.
//   expand EQUATIONS BLOCK MODULE                  the text of one module, to standard output
//   expand -write EQUATIONS BLOCK NAMES OUT        all modules of the block that are named in NAMES (one a line), each at OUT/<its path>.lean
//   expand -sums EQUATIONS BLOCK                  module TAB SHA-256 of its text, for every module of the block
//   expand -check EQUATIONS BLOCK SUMS             every module of the block: SHA-256 of its text against SUMS (module TAB sha256); a line BAD for each other text, last line END
// THE BLOCK: for each module a line  "@ module bytes"  and then so many bytes of text.  Where a list was taken out, the text has  \x01 parameters \x02 :
//   start | system | cut | noise [| corrections [| differences]]
//   start: twelve numbers, a rough zero at the centre of the box, or = for the zero of the list before (same system, same module; lists whose start begins with * are passed over).  system: FM1 or HM1 (see equations.txt), with a when the packed numbers
//   have places of 160 bits, with i when the widths stand as (il% "68 61 ..").  cut: how many low bits of a row of the inverse are left out: 36 or 44 (by the radii), 0, or t and six numbers.  noise: the whole numbers that stand in the places where the
//   inverse is zero in truth.  corrections: places whose rounding went the other way.  differences: where the seeds of a list are not known, what its digits have more than the
//   computed ones, see differences().
// Centre, half widths and radii of the box are read from the lines <name>_pc, _h, _rR, _rI (_uR, _uI for a list <name>_mw) above the list.
#include "lists.h"
#include "sha256.h"
#include <filesystem>
#include <iostream>
#include <set>
static vector<string> cut(const string& s, char c) { vector<string> v; size_t i = 0; for (;;) { size_t j = s.find(c, i); if (j == string::npos) { v.push_back(s.substr(i)); return v; } v.push_back(s.substr(i, j - i)); i = j + 1; } }
struct Maker8 {
  std::map<string, six::Eq> M; std::unique_ptr<six::Series> T; std::map<string, Seed> last; std::map<string, string> def; explicit Maker8(const string& f) : M(six::equations(f)), T(new six::Series) { if (M.empty()) FAIL("no equations in " + f); }
  void differences(const string& d, const List& L) {                 // what the stored digits have more than the computed ones: 12 x 165 numbers of the solution, then 6 x 12 x 35 of the inverse; z7 = seven zeros
    size_t at = 0; std::istringstream f(d); string w; while (f >> w) { if (w[0] == 'z') { at += atol(w.c_str() + 1); continue; } I128 e = num(w); if (at < 1980) { size_t k = at / 165; auto& p = T->X[k / 2]; (k & 1 ? p.i : p.r).c[at % 165] += e; } else { size_t q = at - 1980, k = q / 35; if (k >= 72) FAIL("differences"); auto& p = T->Y[k / 12][k % 12 / 2]; (k & 1 ? p.i : p.r).c[q % 35] += e * ((I128)1 << L.t[k / 12]); } at++; }
  }
  string list(const string& name, const string& p) {
    auto v = cut(p, '|'); if (v.size() < 4) FAIL("parameters of " + name); string sys = v[1].substr(0, 3); List L; L.sfx = v[1].substr(3); if (!L.sfx.empty() && L.sfx.back() == 'i') { L.il = true; L.sfx.pop_back(); } const six::Eq& E = M.at(sys); size_t u = name.rfind('_'); string s = name.substr(0, u), k = name.substr(u + 1); auto get = [&](const string& x) { auto i = def.find(s + "_" + x); if (i == def.end()) FAIL("no line " + s + "_" + x); return numbers(i->second); };
    auto pc = get("pc"), h = get("h"), a = get(k == "mw" ? "uR" : "rR"), b = get(k == "mw" ? "uI" : "rI"); if (pc.size() != 3 || h.size() != 3 || a.size() != 6 || b.size() != 6) FAIL("box of " + name); I128 rad[6]; for (int i = 0; i < 6; i++) rad[i] = std::max(a[i], b[i]);
    double U[12]; if (v[0] == "=") { auto i = last.find(sys); if (i == last.end()) FAIL("no zero before " + name); for (int j = 0; j < 12; j++) U[j] = as_double(i->second.x0[j]); } else { std::istringstream f(v[0][0] == '*' ? v[0].substr(1) : v[0]); for (double& x : U) if (!(f >> x)) FAIL("start of " + name); }
    if (v[2][0] == 't') { std::istringstream f(v[2].substr(1)); for (int& t : L.t) f >> t; } else rows_cut(atoi(v[2].c_str()), rad, L.t); Seed q; if (!seed(E, pc.data(), U, q)) FAIL("the zero of " + name); auto z = numbers(v[3]); size_t n = 0; for (int i = 0; i < 72; i++) if (q.y0[i] == 0) { if (n >= z.size()) FAIL("noise of " + name); q.y0[i] = z[n++]; } if (n != z.size()) FAIL("noise of " + name);
    if (v.size() > 4 && !v[4].empty()) for (auto& e : cut(v[4], ' ')) { size_t c = e.find(':'); int i = atoi(e.c_str() + 1); (e[0] == 'x' ? q.x0[i] : q.y0[i]) = num(e.substr(c + 1)); } T->newton(E, pc.data(), h.data(), q.x0, q.y0); if (v[0][0] != '*') last[sys] = q; if (v.size() > 5) differences(v[5], L); return list_text(*T, L);
  }
  string text(const string& b) {                                      // b: the text with the lists taken out
    last.clear(); def.clear(); string o; o.reserve(b.size() * 2); size_t i = 0; static const string D = "noncomputable def "; while (i < b.size()) { size_t j = b.find('\n', i); if (j == string::npos) j = b.size() - 1; string l = b.substr(i, j + 1 - i); i = j + 1; if (!l.compare(0, 10, "namespace ")) def.clear();
      if (!l.compare(0, D.size(), D)) { size_t e = l.find(' ', D.size()), v = l.find(" := ", e == string::npos ? 0 : e); if (e != string::npos && v != string::npos) { string n = l.substr(D.size(), e - D.size()); size_t p = l.find('\x01'); if (p != string::npos) { size_t q = l.find('\x02', p); if (q == string::npos) FAIL("form of the line " + n); l = l.substr(0, p) + list(n, l.substr(p + 1, q - p - 1)) + l.substr(q + 1); } else { size_t u = n.rfind('_'); if (u != string::npos) { string k = n.substr(u + 1); if (k == "pc" || k == "h" || k == "rR" || k == "rI" || k == "uR" || k == "uI") def[n] = l.substr(v + 4); } } } }
      o += l; }
    return o;
  }
};
int main(int argc, char** a) {
  try {
    string mode = argc > 1 ? a[1] : ""; int k = mode[0] == '-' ? 2 : 1; if ((k == 1 && argc != 4) || (mode == "-write" && argc != 6) || (mode == "-check" && argc != 5) || (mode == "-sums" && argc != 4)) { fprintf(stderr, "expand EQUATIONS BLOCK MODULE | -write EQUATIONS BLOCK NAMES OUT | -check EQUATIONS BLOCK SUMS | -sums EQUATIONS BLOCK\n"); return 2; }
    Maker8 R(a[k]); std::ifstream f(a[k + 1], std::ios::binary); if (!f) FAIL(string("no block ") + a[k + 1]); std::set<string> want; std::unordered_map<string, string> S; string l; if (mode == "-write") { std::ifstream g(a[4]); while (getline(g, l)) want.insert(cut(l, '\t')[0]); } if (mode == "-check") { std::ifstream g(a[4]); while (getline(g, l)) { size_t t = l.find('\t'); S[l.substr(0, t)] = l.substr(t + 1, 64); } } long n = 0, bad = 0;
    while (getline(f, l)) { auto v = cut(l, ' '); if (v.size() != 3 || v[0] != "@") FAIL("form of the block: " + l.substr(0, 60)); size_t z = atol(v[2].c_str()); bool skip = false; if (k == 1 ? v[1] != a[3] : mode == "-write" && !want.count(v[1])) skip = true; string b(z, 0); f.read(&b[0], z); if ((size_t)f.gcount() != z) FAIL("block ends early"); if (skip) continue;
      if (mode == "-sums") { printf("%s\t%s\n", v[1].c_str(), sha256(R.text(b)).c_str()); continue; }
      if (k == 1) { string t = R.text(b); fwrite(t.data(), 1, t.size(), stdout); return 0; } if (mode == "-write") { string t = R.text(b), o = a[5]; for (auto& d : cut(v[1], '.')) { std::filesystem::create_directory(o); o += "/" + d; } std::ofstream g(o + ".lean", std::ios::binary); g.write(t.data(), t.size()); if (!g) FAIL("cannot write " + o); continue; }
      n++; string why; try { string s = sha256(R.text(b)); auto i = S.find(v[1]); if (i == S.end()) why = "not in the list"; else if (i->second != s) why = "another text " + s; } catch (std::exception& e) { why = e.what(); } if (!why.empty()) { bad++; printf("BAD\t%s\t%s\n", v[1].c_str(), why.c_str()); } }
    if (k == 1) { fprintf(stderr, "no module %s in %s\n", a[3], a[2]); return 1; } if (mode == "-check") printf("END\t%s\t%ld\tother\t%ld\n", a[3], n, bad); return 0;
  } catch (std::exception& e) { fprintf(stderr, "expand: %s\n", e.what()); return 2; }
}

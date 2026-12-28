// expand.cpp : Lean texts out of blocks in which every certificate stands as its box and a few numbers.
//   expand EQUATIONS BLOCK MODULE                  the text of one module, to standard output
//   expand -write EQUATIONS BLOCK NAMES OUT        all modules of the block that are named in NAMES (one a line), each at OUT/<its path>.lean
//   expand -sums EQUATIONS BLOCK                  module TAB SHA-256 of its text, for every module of the block
//   expand -check EQUATIONS BLOCK SUMS             every module of the block: SHA-256 of its text against SUMS (module TAB sha256); a line BAD for each other text, last line END
// THE BLOCK: for each module a line  "@ module bytes"  and then so many bytes of text.  Where a certificate was taken out, the text has  \x01 parameters \x02  behind the line  "-- name box ..":
//   number|kind.rows|low bits left out of the solution|low bits left out of the inverse|zero[|corrections]
//   zero: a rough zero at the centre of the box, or = for the zero of the certificate before.  corrections: digits whose rounding went the other way (x: solution, y: inverse), number:digit:difference.
#include "lean.h"
#include "sha256.h"
#include <filesystem>
#include <iostream>
#include <set>
#include <unordered_map>
static string whole(Maker& M, const string& b) { M.have = 0; string o; o.reserve(b.size() * 4); size_t i = 0; for (;;) { size_t p = b.find('\x01', i); if (p == string::npos) { o.append(b, i, string::npos); return o; } o.append(b, i, p - i); size_t q = b.find('\x02', p); if (q == string::npos) FAIL("form of the block"); size_t e = o.size() - 1, a = o.rfind('\n', e - 1); i128 box[6]; if (!box_of(o.substr(a + 1, e - a - 1), box)) FAIL("no box before a certificate"); o += M.certificate(b.substr(p + 1, q - p - 1), box); i = q + 1; } }
int main(int argc, char** a) {
  try {
    string mode = argc > 1 ? a[1] : ""; int k = mode[0] == '-' ? 2 : 1; if ((k == 1 && argc != 4) || (mode == "-write" && argc != 6) || (mode == "-check" && argc != 5) || (mode == "-sums" && argc != 4)) { fprintf(stderr, "expand EQUATIONS BLOCK MODULE | -write EQUATIONS BLOCK NAMES OUT | -check EQUATIONS BLOCK SUMS | -sums EQUATIONS BLOCK\n"); return 2; }
    Maker R(a[k]); std::ifstream f(a[k + 1], std::ios::binary); if (!f) FAIL(string("no block ") + a[k + 1]); std::set<string> want; std::unordered_map<string, string> S; string l; if (mode == "-write") { std::ifstream g(a[4]); while (getline(g, l)) want.insert(cut(l, '\t')[0]); } if (mode == "-check") { std::ifstream g(a[4]); while (getline(g, l)) { size_t t = l.find('\t'); S[l.substr(0, t)] = l.substr(t + 1, 64); } } long n = 0, bad = 0;
    while (getline(f, l)) { auto v = cut(l, ' '); if (v.size() != 3 || v[0] != "@") FAIL("form of the block: " + l.substr(0, 60)); size_t z = atol(v[2].c_str()); bool skip = false; if (k == 1 ? v[1] != a[3] : mode == "-write" && !want.count(v[1])) skip = true; string b(z, 0); f.read(&b[0], z); if ((size_t)f.gcount() != z) FAIL("block ends early"); if (skip) continue;
      if (mode == "-sums") { printf("%s\t%s\n", v[1].c_str(), sha256(whole(R, b)).c_str()); continue; }
      if (k == 1) { string t = whole(R, b); fwrite(t.data(), 1, t.size(), stdout); return 0; } if (mode == "-write") { string t = whole(R, b), o = a[5]; for (auto& d : cut(v[1], '.')) { std::filesystem::create_directory(o); o += "/" + d; } std::ofstream g(o + ".lean", std::ios::binary); g.write(t.data(), t.size()); if (!g) FAIL("cannot write " + o); continue; }
      n++; string why; try { string s = sha256(whole(R, b)); auto i = S.find(v[1]); if (i == S.end()) why = "not in the list"; else if (i->second != s) why = "another text " + s; } catch (std::exception& e) { why = e.what(); } if (!why.empty()) { bad++; printf("BAD\t%s\t%s\n", v[1].c_str(), why.c_str()); } }
    if (k == 1) { fprintf(stderr, "no module %s in %s\n", a[3], a[2]); return 1; } if (mode == "-check") printf("END\t%s\t%ld\tother\t%ld\n", a[3], n, bad); return 0;
  } catch (std::exception& e) { fprintf(stderr, "expand: %s\n", e.what()); return 2; }
}

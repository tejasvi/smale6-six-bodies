// lists.cpp: reads the two lists of all files of the proof (files.tsv: NAME <tab> SHA-256, in rising order; imports.tsv: NAME <tab> direct imports, separated by commas).
//
//   g++ -O2 -std=c++17 -o lists lists.cpp
//   ./lists check  FILES IMPORTS          every name once and in rising order, every sum 64 hexadecimal digits, every file with a row of imports,
//                                         every import a file of the list or a module of Lean or Mathlib, no circle; prints the numbers
//   ./lists below  NAME FILES IMPORTS     all files at or below NAME (what has to be there before NAME can be checked), with their sums
//   ./lists order  WANTED FILES IMPORTS   WANTED = a file with names, one a line: everything at or below them, so that every file comes after its imports:
//                                         LEVEL <tab> NAME <tab> SHA-256 <tab> its direct imports in the list (files of one level can be compiled at the same time)
//   ./lists sizes  WANTED FILES IMPORTS   for each of these names: how many files stand at or below it, and the length of the longest chain below it
//   ./lists pick   WANTED TABLE           the lines of a table (NAME <tab> ..) whose name stands in the file WANTED
//   ./lists sample N SEED FILES           N names drawn by lot (the same N and SEED give the same names)
//
// FILES and IMPORTS may be pipes. The lists come in parts:   ./lists check <(zstd -dc files.*.tsv.zst) <(zstd -dc imports.*.tsv.zst)
// Memory: about 25 GB for the whole proof ("sample" needs almost none).
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static void die(const string& s) { fprintf(stderr, "lists: %s\n", s.c_str()); exit(2); }
struct Reader {  // lines of any length
  FILE* f; vector<char> b; size_t p = 0, e = 0; bool end = false; string path;
  Reader(const char* n) : f(fopen(n, "rb")), b(1 << 24), path(n) { if (!f) die(string("cannot open ") + n); }
  bool line(const char*& s, size_t& n) {
    for (;;) {
      char* q = p < e ? (char*)memchr(&b[p], '\n', e - p) : nullptr;
      if (q) { s = &b[p]; n = q - &b[p]; p += n + 1; return true; }
      if (end) { if (p < e) { s = &b[p]; n = e - p; p = e; return true; } return false; }
      if (p) { memmove(&b[0], &b[p], e - p); e -= p; p = 0; }
      if (e == b.size()) b.resize(b.size() * 2);
      size_t r = fread(&b[e], 1, b.size() - e, f); if (!r) { if (ferror(f)) die("read error in " + path); end = true; } e += r;
    }
  }
};
static u64 hsh(const char* s, size_t n) { u64 h = 1469598103934665603ULL ^ n; for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ULL; } h ^= h >> 32; h *= 0x9E3779B97F4A7C15ULL; return h ^ (h >> 29); }
static vector<char> nm; static vector<u64> of; static vector<u32> ht; static u64 mask; static vector<unsigned char> sums;
static u32 count() { return (u32)(of.size() - 1); }
static string name(u32 i) { return string(&nm[of[i]], of[i + 1] - of[i]); }
static u32 find(const char* s, size_t n) { for (u64 h = hsh(s, n) & mask;; h = (h + 1) & mask) { u32 v = ht[h]; if (!v) return UINT32_MAX; v--; if (of[v + 1] - of[v] == n && !memcmp(&nm[of[v]], s, n)) return v; } }
static int hexv(char c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1; }
static void load(const char* path, bool keep) {
  Reader r(path); const char* s; size_t n; of.push_back(0); u64 bad = 0, order = 0; nm.reserve(1 << 28);
  while (r.line(s, n)) {
    const char* t = (const char*)memchr(s, '\t', n); if (!t) die("a line without a tab in " + string(path)); size_t k = t - s; bool ok = n - k - 1 == 64;
    for (size_t i = k + 1; ok && i < n; i++) if (hexv(s[i]) < 0) ok = false; if (!ok) bad++;
    if (of.size() > 1) { size_t a = of[of.size() - 2], l = of.back() - a, m = min(l, k); int c = memcmp(&nm[a], s, m); if (c > 0 || (c == 0 && l >= k)) order++; }
    if (keep && ok) for (size_t i = k + 1; i < n; i += 2) sums.push_back((unsigned char)(hexv(s[i]) * 16 + hexv(s[i + 1])));
    nm.insert(nm.end(), s, s + k); of.push_back(nm.size());
  }
  if (bad) die(to_string(bad) + " lines without a sum of 64 hexadecimal digits"); if (order) die(to_string(order) + " names not in rising order, or twice");
  mask = 1; while (mask < (u64)count() * 3 / 2) mask <<= 1; ht.assign(mask, 0); mask--;
  for (u32 i = 0; i < count(); i++) { u64 h = hsh(&nm[of[i]], of[i + 1] - of[i]) & mask; while (ht[h]) h = (h + 1) & mask; ht[h] = i + 1; }
}
static vector<u64> st; static vector<u32> dg, ed; static unordered_map<string, u64> outside;
static void imports(const char* path) {
  Reader r(path); const char* s; size_t n; st.assign(count(), UINT64_MAX); dg.assign(count(), 0); u64 rows = 0;
  while (r.line(s, n)) {
    const char* t = (const char*)memchr(s, '\t', n); if (!t) die("a line without a tab in " + string(path)); u32 v = find(s, t - s);
    if (v == UINT32_MAX) die("a row of imports for a file that is not in the list: " + string(s, t - s)); if (st[v] != UINT64_MAX) die("two rows of imports for " + name(v)); st[v] = ed.size(); rows++;
    for (const char *a = t + 1, *e = s + n; a < e;) { const char* c = (const char*)memchr(a, ',', e - a); if (!c) c = e; u32 w = find(a, c - a); if (w != UINT32_MAX) ed.push_back(w); else if (c > a) outside[string(a, c - a)]++; a = c + 1; }
    dg[v] = (u32)(ed.size() - st[v]);
  }
  if (rows != count()) die("files without a row of imports: " + to_string(count() - rows));
}
int main(int c, char** a) {
  string m = c > 1 ? a[1] : "";
  if (m == "check" && c == 4) {
    load(a[2], false); imports(a[3]); u32 N = count(); vector<unsigned char> col(N, 0); vector<u32> lev(N, 0), stack; vector<u32> pos; u32 top = 0, deep = 0; vector<unsigned char> used(N, 0); for (u32 w : ed) used[w] = 1;
    for (u32 v0 = 0; v0 < N; v0++) if (!col[v0]) {
      stack.push_back(v0); pos.push_back(0); col[v0] = 1;
      while (!stack.empty()) {
        u32 v = stack.back(); if (pos.back() < dg[v]) { u32 w = ed[st[v] + pos.back()++]; if (col[w] == 1) die("a circle through " + name(w)); if (!col[w]) { col[w] = 1; stack.push_back(w); pos.push_back(0); } }
        else { u32 l = 0; for (u32 i = 0; i < dg[v]; i++) l = max(l, lev[ed[st[v] + i]] + 1); lev[v] = l; if (l > lev[deep]) deep = v; col[v] = 2; stack.pop_back(); pos.pop_back(); }
      }
    }
    vector<string> tops; for (u32 v = 0; v < N; v++) if (!used[v]) { top++; if (tops.size() < 12) tops.push_back(name(v)); }
    printf("files %u\nimports of files of the list %zu\nno circle; longest chain of imports %u, ends at %s\n", N, ed.size(), lev[deep], name(deep).c_str());
    u64 o = 0; for (auto& p : outside) o += p.second; printf("imports of modules outside the list %llu, different ones %zu\n", (unsigned long long)o, outside.size());
    for (auto& p : outside) { const string& x = p.first; if (x.compare(0, 4, "Init") && x.compare(0, 3, "Std") && x.compare(0, 4, "Lean") && x.compare(0, 7, "Mathlib") && x.compare(0, 9, "Batteries") && x.compare(0, 5, "Aesop") && x.compare(0, 2, "Qq") && x.compare(0, 12, "ProofWidgets") && x.compare(0, 9, "Plausible") && x.compare(0, 11, "ImportGraph") && x.compare(0, 16, "LeanSearchClient")) printf("NOT OF LEAN OR MATHLIB: %s (%llu)\n", x.c_str(), (unsigned long long)p.second); }
    printf("files that no other file imports %u:", top); for (auto& x : tops) printf(" %s", x.c_str()); printf("\n"); return 0;
  }
  if (m == "below" && c == 5) {
    load(a[3], true); imports(a[4]); u32 v0 = find(a[2], strlen(a[2])); if (v0 == UINT32_MAX) die(string("not in the list: ") + a[2]); vector<unsigned char> on(count(), 0); vector<u32> q{v0}; on[v0] = 1; u64 k = 0;
    while (!q.empty()) { u32 v = q.back(); q.pop_back(); for (u32 i = 0; i < dg[v]; i++) { u32 w = ed[st[v] + i]; if (!on[w]) { on[w] = 1; q.push_back(w); } } }
    for (u32 v = 0; v < count(); v++) if (on[v]) { k++; fwrite(&nm[of[v]], 1, of[v + 1] - of[v], stdout); putchar('\t'); for (int i = 0; i < 32; i++) printf("%02x", sums[(u64)v * 32 + i]); putchar('\n'); }
    fprintf(stderr, "files at or below %s: %llu\n", a[2], (unsigned long long)k); return 0;
  }
  if (m == "order" && c == 5) {
    vector<string> want; { Reader r(a[2]); const char* s; size_t n; while (r.line(s, n)) if (n) want.emplace_back(s, n); }
    load(a[3], true); imports(a[4]); vector<unsigned char> on(count(), 0); vector<u32> q, lev(count(), 0), pos, stack; string miss; u64 nm_ = 0;
    for (auto& w : want) { u32 v = find(w.data(), w.size()); if (v == UINT32_MAX) { if (nm_++ < 5) miss += " " + w; } else if (!on[v]) { on[v] = 1; q.push_back(v); } } if (nm_) die(to_string(nm_) + " names not in the list:" + miss);
    vector<u32> roots = q; while (!q.empty()) { u32 v = q.back(); q.pop_back(); for (u32 i = 0; i < dg[v]; i++) { u32 w = ed[st[v] + i]; if (!on[w]) { on[w] = 1; q.push_back(w); } } }
    vector<unsigned char> done(count(), 0); u32 top = 0; u64 k = 0;
    for (u32 r : roots) if (!done[r]) { stack.push_back(r); pos.push_back(0); while (!stack.empty()) { u32 v = stack.back(); if (pos.back() < dg[v]) { u32 w = ed[st[v] + pos.back()++]; if (!done[w]) { if (stack.size() > count()) die("a circle"); stack.push_back(w); pos.push_back(0); } } else { u32 l = 0; for (u32 i = 0; i < dg[v]; i++) l = max(l, lev[ed[st[v] + i]] + 1); lev[v] = l; top = max(top, l); done[v] = 1; stack.pop_back(); pos.pop_back(); } } }
    vector<vector<u32>> by(top + 1); for (u32 v = 0; v < count(); v++) if (on[v]) { by[lev[v]].push_back(v); k++; }
    for (u32 l = 0; l <= top; l++) for (u32 v : by[l]) { printf("%u\t", l); fwrite(&nm[of[v]], 1, of[v + 1] - of[v], stdout); putchar('\t'); for (int i = 0; i < 32; i++) printf("%02x", sums[(u64)v * 32 + i]); putchar('\t'); for (u32 i = 0; i < dg[v]; i++) { u32 w = ed[st[v] + i]; if (i) putchar(','); fwrite(&nm[of[w]], 1, of[w + 1] - of[w], stdout); } putchar('\n'); }
    fprintf(stderr, "files %llu in %u levels\n", (unsigned long long)k, top + 1); return 0;
  }
  if (m == "sizes" && c == 5) {
    vector<string> want; { Reader r(a[2]); const char* s; size_t n; while (r.line(s, n)) if (n) want.emplace_back(s, n); }
    load(a[3], false); imports(a[4]); vector<u32> mark(count(), 0), q, lev(count(), 0); vector<unsigned char> done(count(), 0); vector<u32> stack, pos; u32 k = 0;
    for (auto& w : want) { u32 v0 = find(w.data(), w.size()); if (v0 == UINT32_MAX) { printf("%s\t-\t-\n", w.c_str()); continue; } k++; q.assign(1, v0); mark[v0] = k; u64 z = 0;
      while (!q.empty()) { u32 v = q.back(); q.pop_back(); z++; for (u32 i = 0; i < dg[v]; i++) { u32 x = ed[st[v] + i]; if (mark[x] != k) { mark[x] = k; q.push_back(x); } } }
      if (!done[v0]) { stack.push_back(v0); pos.push_back(0); while (!stack.empty()) { u32 v = stack.back(); if (pos.back() < dg[v]) { u32 x = ed[st[v] + pos.back()++]; if (!done[x]) { stack.push_back(x); pos.push_back(0); } } else { u32 l = 0; for (u32 i = 0; i < dg[v]; i++) l = max(l, lev[ed[st[v] + i]] + 1); lev[v] = l; done[v] = 1; stack.pop_back(); pos.pop_back(); } } }
      printf("%s\t%llu\t%u\n", w.c_str(), (unsigned long long)z, lev[v0]); }
    return 0;
  }
  if (m == "pick" && c == 4) {
    unordered_map<string, char> want; { Reader r(a[2]); const char* s; size_t n; while (r.line(s, n)) if (n) want.emplace(string(s, n), 0); }
    Reader r(a[3]); const char* s; size_t n; string k; while (r.line(s, n)) { const char* t = (const char*)memchr(s, '\t', n); k.assign(s, t ? t - s : n); if (want.count(k)) { fwrite(s, 1, n, stdout); putchar('\n'); } } return 0;
  }
  if (m == "sample" && c == 5) {  // reservoir with splitmix64
    u64 n = strtoull(a[2], 0, 10), x = strtoull(a[3], 0, 10), i = 0; vector<string> R; auto rnd = [&]() { u64 z = (x += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); };
    Reader r(a[4]); const char* s; size_t l; while (r.line(s, l)) { if (R.size() < n) R.emplace_back(s, l); else { u64 j = rnd() % (i + 1); if (j < n) R[j].assign(s, l); } i++; } for (auto& y : R) printf("%s\n", y.c_str()); return 0;
  }
  fprintf(stderr, "usage: lists check FILES IMPORTS | lists below NAME FILES IMPORTS | lists order WANTED FILES IMPORTS | lists sizes WANTED FILES IMPORTS | lists pick WANTED TABLE | lists sample N SEED FILES\n"); return 2;
}

// boxes.cpp: writes the Lean files of the box family out of the table of boxes.   zstd -dc data/boxes.tsv.zst | boxes MODULE OUT        the file of MODULE and all files that share a tree with it, under OUT
//            environment THREADS=n: trees with more than 2000 leaves are computed by n threads;  LEAVES=a-b with --all, --sums, --check: only units with a to b leaves
//            zstd -dc data/boxes.tsv.zst | boxes --all OUT PROCESSES [K R1 R2]       all files, every tree once (or the units whose number modulo K lies in R1 .. R2); units whose files are all there already are left out
//            zstd -dc data/boxes.tsv.zst | boxes --sums FILE PROCESSES [K R1 R2]     computes the same and adds a line module TAB SHA-256 for every file to FILE, in no order; writes no other file
//            zstd -dc data/boxes.tsv.zst | boxes --check SUMS PROCESSES [K R1 R2]    computes the same and holds each file against SUMS (module TAB SHA-256), writes nothing
// The table (fields between TAB):  H / E / C / F number text = heads, preludes, leaf checks, proofs of a leaf line (\n, \t, \\ escaped);  U number = a unit: trees and the files made of them
//   T chart r|c floor start shape [corrections]     a tree: chart, real or complex, least radius (0 = none), start values of the six unknowns at the centre of the box (re im pairs, real trees only re; "-" = none, all numbers stand in the corrections), shape ('.' in it: this quarter is not in the proof);
//                                      corrections (few trees): k:r0,..,r5 = the final radii of leaf k, k=NUMBER = its whole packed number
//   M module head                      then its sections:  P box E C F m2c h2 m3c h3 pieces;  S box E C chart m2c h2 m3c h3 trees inner;  L box E C chart m2c h2 m3c h3;  p, s = P, S in the older form
//   M module -1                        followed by  X text: a file kept as text; \\La;path; stands for the packed number of the leaf at that path of tree a;  N a m2c h2 m3c h3 = the box of tree a
//   pieces: a+n@t = the whole trees a .. a+n-1 of the unit as numbers t ..;  a@t/path = one piece of the cut tree a;  gK:a+n = list K of the older form.   m2c .. h3 = "=": as in the section before
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <gmp.h>
#include <atomic>
#include <algorithm>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#include "text.hpp"
#include "sha256.hpp"
extern "C" int follow_tree(int chart, int is_real, const double start[12], int64_t m2c, int64_t h2, int64_t m3c, int64_t h3, const char *shape, int nleaf, const unsigned char *fp, char *flag, double minrad, const char *fix, mpz_t *N, int *bad_hc, int *second, const char **why);
extern "C" int follow_threads;
static vector<string> cut(const string &l, char c) { vector<string> v; size_t a = 0; for (;;) { size_t b = l.find(c, a); if (b == string::npos) { v.push_back(l.substr(a)); return v; } v.push_back(l.substr(a, b - a)); a = b + 1; } }
static string plain(const string &x) { string r; for (size_t i = 0; i < x.size(); i++) if (x[i] == '\\' && i + 1 < x.size()) { char c = x[++i]; r += c == 'n' ? '\n' : c == 't' ? '\t' : c; } else r += x[i]; return r; }
struct Tree { int chart, n; bool real, given; double floor_, start[12]; string shape, fix, m2c, h2, m3c, h3; vector<string> number; string why; };
static std::unordered_map<string, string> form;                                                                    // "H3" -> text
static void need(bool b, const string &what) { if (!b) { fprintf(stderr, "boxes: %s\n", what.c_str()); exit(3); } }
static bool compute(Tree &t) { if (t.given) { t.number.assign(t.n, ""); mpz_t z; mpz_init(z); int have = 0; for (auto &x : cut(t.fix, ' ')) { size_t e = x.find('='); int k = atoi(x.c_str()); if (e == string::npos || k < 0 || k >= t.n || mpz_set_str(z, x.c_str() + e + 1, 10)) break; t.number[k].assign((const char *)mpz_limbs_read(z), 8 * mpz_size(z)); have++; } mpz_clear(z); t.why = "numbers of the leaves"; return have == t.n; }
    mpz_t *N = (mpz_t *)malloc(sizeof(mpz_t) * (t.n + 1)); for (int i = 0; i < t.n; i++) mpz_init(N[i]); vector<char> flag(t.n + 1); int a = 0, b = 0; const char *why = "";
    int r = follow_tree(t.chart, t.real, t.start, atoll(t.m2c.c_str()), atoll(t.h2.c_str()), atoll(t.m3c.c_str()), atoll(t.h3.c_str()), t.shape.c_str(), t.n, nullptr, flag.data(), t.floor_, t.fix.empty() ? nullptr : t.fix.c_str(), N, &a, &b, &why);
    t.number.resize(t.n); for (int i = 0; i < t.n; i++) { t.number[i].assign((const char *)mpz_limbs_read(N[i]), 8 * mpz_size(N[i])); mpz_clear(N[i]); } free(N); t.why = why; return r == 0; }
// the subtree at a path: walks the shape to it and builds the nodes with the numbers of the leaves
static std::unique_ptr<Node> build(const Tree &t, size_t &p, int &k, bool make) { char c = t.shape[p++]; if (c == '.') return nullptr; if (c != '/') { std::unique_ptr<Node> n; if (make) { n = std::make_unique<Node>(); n->number = &t.number[k]; } k++; return n; } std::unique_ptr<Node> n; if (make) n = std::make_unique<Node>(); for (int q = 0; q < 4; q++) { auto x = build(t, p, k, make); if (make) n->ch[q] = std::move(x); } return n; }
static std::unique_ptr<Node> subtree(const Tree &t, const string &path) { size_t p = 0; int k = 0; for (size_t i = 1; i < path.size(); i++) { need(t.shape[p] == '/', "path " + path); p++; for (int q = 0; q < path[i] - '0'; q++) build(t, p, k, false); } return build(t, p, k, true); }
static vector<Module> unit(const vector<string> &lines, vector<Tree> &T, bool &ok, string &why) { vector<Module> out; ok = true;
    for (auto &l : lines) if (l[0] == 'T') { auto f = cut(l, '\t'); need(f.size() == 6 || f.size() == 7, "tree line");  Tree t; t.chart = atoi(f[1].c_str()); t.real = f[2] == "r"; t.floor_ = atof(f[3].c_str()); t.given = f[4] == "-"; auto s = cut(f[4], ' '); need(t.given || s.size() == (t.real ? 6u : 12u), "start values"); for (int i = 0; i < 12; i++) t.start[i] = t.given ? 0 : t.real ? (i % 2 ? 0 : atof(s[i / 2].c_str())) : atof(s[i].c_str()); t.shape = f[5]; if (f.size() == 7) t.fix = f[6]; t.n = std::count_if(t.shape.begin(), t.shape.end(), [](char c) { return c != '/' && c != '.'; }); T.push_back(std::move(t)); }
    string b[4]; auto ref = [&](const vector<string> &f, int i) { if (f[i] != "=") for (int k = 0; k < 4; k++) b[k] = f[i + k]; return f[i] == "=" ? i + 1 : i + 4; };
    for (int pass = 0; pass < 2; pass++) { if (pass) for (auto &t : T) if (!compute(t)) { ok = false; why = t.why; } if (pass && !ok) return out;     // first pass: every tree learns its box from the sections that use it
        for (auto &l : lines) { char c = l[0]; if (c == 'T' || c == 'U') continue; auto f = cut(l, '\t'); if (c == 'N') { Tree &t = T.at(atoi(f[1].c_str())); t.m2c = f[2]; t.h2 = f[3]; t.m3c = f[4]; t.h3 = f[5]; continue; }
            if (c == 'X') { if (pass) { string &o = out.back().header; const string &x = f[1]; for (size_t i = 0; i < x.size(); i++) { if (x[i] != '\\') { o += x[i]; continue; } char e = x[++i]; if (e != 'L') { o += e == 'n' ? '\n' : e == 't' ? '\t' : e; continue; } size_t j = x.find(';', i), k = x.find(';', j + 1); auto n = subtree(T.at(atoi(x.c_str() + i + 1)), x.substr(j + 1, k - j - 1)); need(n->number, "leaf path"); put_number(o, *n->number); i = k; } } continue; } if (c == 'M') { if (pass) { out.emplace_back(); out.back().name = f[1]; if (f[2] == "-1") continue; string h = form.at("H" + f[2]); if (h.compare(0, 7, "@PARTS@") == 0) h = "@" + h.substr(7); out.back().header = h; } continue; }
            Section s; s.kind = c; s.box = f[1]; int i; if (c == 'P' || c == 'p') i = ref(f, 5); else i = ref(f, 5); s.m2c = b[0]; s.h2 = b[1]; s.m3c = b[2]; s.h3 = b[3];
            if (c == 'P' || c == 'p') { if (pass) { s.prelude = form.at("E" + f[2]); s.lc = form.at("C" + f[3]); s.proof = form.at("F" + f[4]); } for (auto &x : cut(f[i], ' ')) { int g = -1; string y = x; if (y[0] == 'g') { g = atoi(y.c_str() + 1); y = y.substr(y.find(':') + 1); } int a = atoi(y.c_str()), n = 1, t0 = -1; string path = "r"; size_t k = y.find('+'); if (k != string::npos) n = atoi(y.c_str() + k + 1); k = y.find('@'); if (k != string::npos) t0 = atoi(y.c_str() + k + 1); k = y.find('/'); if (k != string::npos) path = y.substr(k + 1);
                    for (int j = 0; j < n; j++) { Tree &t = T.at(a + j); if (!pass) { t.m2c = b[0]; t.h2 = b[1]; t.m3c = b[2]; t.h3 = b[3]; continue; } Piece p; p.ti = t0 < 0 ? -1 : t0 + j; p.path = path; p.group = g; p.t = subtree(t, path); s.pieces.push_back(std::move(p)); } } }
            else if (pass) { s.prelude = form.at("E" + f[2]); s.lc = form.at("C" + f[3]); s.chart = f[4];
                if (c == 'S') { for (auto &x : cut(f[i], ',')) { int a = atoi(x.c_str()), z = a; size_t k = x.find('-'); if (k != string::npos) z = atoi(x.c_str() + k + 1); s.trees.push_back({a, z}); } if (!f[i + 1].empty()) for (auto &x : cut(f[i + 1], ',')) s.inner.push_back({atoi(x.c_str()), x.substr(x.find(':') + 1)}); }
                if (c == 's') s.nparts = atoi(f[i].c_str()); }
            if (pass) { Module &m = out.back(); if (m.sec.empty() && c == 'S' && m.header[0] == '@') { size_t e = m.header.find('@', 1); int n = atoi(m.header.c_str() + 1); string h; for (int k = 0; k < n; k++) h += "import C143CORN.M" + s.box + "Q" + std::to_string(k) + "\n"; m.header = h + m.header.substr(e + 1); } m.sec.push_back(std::move(s)); } } }
    return out; }
static string path_of(const string &out, const string &name) { string p = out + "/"; for (char c : name) p += c == '.' ? '/' : c; return p + ".lean"; }
// a file gets its name when it is whole: calls side by side do not disturb each other, and a file that is there is complete
static void write_file(const string &out, const Module &m) { string p = path_of(out, m.name), w = p + "." + std::to_string(getpid()) + ".part", t = print_module(m);
    for (size_t i = 1; i < p.size(); i++) if (p[i] == '/') mkdir(p.substr(0, i).c_str(), 0777);
    FILE *f = fopen(w.c_str(), "w"); need(f, "cannot write " + w); need(fwrite(t.data(), 1, t.size(), f) == t.size() && !fclose(f) && !rename(w.c_str(), p.c_str()), "write " + p); }
int main(int c, char **v) { if (c < 3) { fprintf(stderr, "usage: boxes MODULE OUT  |  boxes --all OUT PROCESSES [K R1 R2]  |  boxes --sums FILE PROCESSES [K R1 R2]  |  boxes --check SUMS PROCESSES [K R1 R2]   (the table on stdin)\n"); return 2; } std::ios::sync_with_stdio(false); if (const char *t = getenv("THREADS")) follow_threads = std::max(1, atoi(t)); bool all = !strcmp(v[1], "--all"), sums = !strcmp(v[1], "--sums"), chk = all || sums || !strcmp(v[1], "--check"); vector<vector<string>> U; vector<string> cur; string l; bool hit = false;
    auto flush = [&]() { if (!cur.empty() && (chk || hit)) U.push_back(cur); cur.clear(); hit = false; };
    while (std::getline(std::cin, l)) { if (l.empty()) continue; if (strchr("HECF", l[0]) && l[1] == '\t') { auto f = cut(l, '\t'); form[string(1, l[0]) + f[1]] = plain(f[2]); continue; } if (l[0] == 'U') { flush(); if (!chk && !U.empty()) break; } if (l[0] == 'M' && !chk && cut(l, '\t')[1] == v[1]) hit = true; cur.push_back(l); } flush();
    if (!chk) { static char rest[1 << 16]; while (std::cin.read(rest, sizeof rest) || std::cin.gcount() > 0) {}      // the table is read to its end: so the unpacker ends without a fault, and a damaged table is noticed
        need(!U.empty(), string("no such module in the table: ") + v[1]); bool ok; string why; vector<Tree> T; auto M = unit(U[0], T, ok, why); need(ok, "not built: " + why); for (auto &m : M) write_file(v[2], m); printf("%zu files\n", M.size()); return 0; }
    int to = -1; if (sums) { to = open(v[2], O_WRONLY | O_CREAT | O_APPEND, 0666); need(to >= 0, string("cannot write ") + v[2]); }
    std::unordered_map<string, string> want; if (!all && !sums) { FILE *f = fopen(v[2], "r"); need(f, "sums"); char n[400], s[80]; while (fscanf(f, "%399s %79s", n, s) == 2) want[n] = s; fclose(f); } int NP = c > 3 ? atoi(v[3]) : 1, K = c > 5 ? atoi(v[4]) : 1, R = c > 5 ? atoi(v[5]) : 0, R2 = c > 6 ? atoi(v[6]) : R;
    vector<size_t> n(U.size(), 0); for (size_t i = 0; i < U.size(); i++) for (auto &x : U[i]) if (x[0] == 'T') { size_t a = 0; for (int k = 0; k < 5; k++) a = x.find('\t', a) + 1; for (; a < x.size() && x[a] != '\t'; a++) n[i] += x[a] != '/' && x[a] != '.'; }
    size_t lo = 0, hi = -1; if (const char *q = getenv("LEAVES")) sscanf(q, "%zu-%zu", &lo, &hi); long leaves = 0; vector<int> o; for (size_t i = 0; i < U.size(); i++) if ((int)(i % K) >= R && (int)(i % K) <= R2 && n[i] >= lo && n[i] <= hi) { o.push_back(i); leaves += n[i]; } auto size = [&](int i) { return n[i]; }; std::sort(o.begin(), o.end(), [&](int a, int b) { return size(a) > size(b); });
    std::atomic<long> *sh = (std::atomic<long> *)mmap(nullptr, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    for (int w = 0; w < NP; w++) if (!fork()) { bool front = w % 4 == 0; for (;;) {      // a quarter of the processes begins with the largest units, the others with the smallest: so the memory stays small
        long s = sh[0], i; do { long a = s >> 32, z = s & 0xffffffff; if (a + z >= (long)o.size()) { i = -1; break; } i = front ? a : (long)o.size() - 1 - z; } while (!sh[0].compare_exchange_weak(s, front ? s + (1l << 32) : s + 1)); if (i < 0) break;
        if (all) { long there = 0, asked = 0; for (auto &x : U[o[i]]) if (x[0] == 'M') { asked++; there += !access(path_of(v[2], cut(x, '\t')[1]).c_str(), F_OK); } if (there == asked) { sh[4] += there; continue; } }
        bool ok; string why; vector<Tree> T; auto M = unit(U[o[i]], T, ok, why); if (!ok) { sh[3]++; printf("NOT BUILT %s: %s\n", U[o[i]][0].c_str(), why.c_str()); }
        if (sums) { string t; for (auto &m : M) t += m.name + "\t" + Sha256::hex(print_module(m)) + "\n"; need(write(to, t.data(), t.size()) == (ssize_t)t.size(), string("write ") + v[2]); sh[1] += M.size(); continue; }
        for (auto &m : M) { if (all) { write_file(v[2], m); sh[1]++; continue; } auto a = want.find(m.name); if (a != want.end() && a->second == Sha256::hex(print_module(m))) sh[1]++; else { sh[2]++; printf("%s %s\n", a == want.end() ? "NO SUM" : "OTHER", m.name.c_str()); } } fflush(stdout); } _exit(0); }
    int st, bad = 0; while (wait(&st) > 0) bad += st != 0;
    if (all) printf("%ld files written, %ld were there already, %ld of %zu units not built, %d processes with a fault\n", (long)sh[1], (long)sh[4], (long)sh[3], o.size(), bad);
    else if (sums) printf("%ld sums written, %ld of %zu units not built, %d processes with a fault\n", (long)sh[1], (long)sh[3], o.size(), bad); else printf("CHECKED %zu of %zu units with %ld leaves: %ld files the same, %ld not, %ld units not built, %d processes with a fault\n", o.size(), U.size(), leaves, (long)sh[1], (long)sh[2], (long)sh[3], bad); return bad || sh[2] || sh[3]; }

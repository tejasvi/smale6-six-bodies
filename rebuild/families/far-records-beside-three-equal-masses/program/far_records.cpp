// far_records.cpp: writes the Lean texts of the packages PStarBridgeFarRec and PStarBridgeFarHost for the 827 leaves of data/leaves.tsv.
//   far_records DATA names                 the names of all modules
//   far_records DATA write OUT LIST        the modules named in the file LIST, to OUT/<module>.lean
//   far_records DATA all OUT [K N]         all modules (of every N-th leaf, from the K-th on; K = 0 to N-1)
//   far_records DATA sums [K N]            writes nothing, prints one line a module: name TAB SHA-256
// THREADS = how many threads work side by side (default: all processors)
#include "joint.h"
#include "sha256.h"
#include "start.h"
#include <array>
#include <atomic>
#include <memory>
#include <mutex>
#include <set>
#include <thread>
#include <unistd.h>
static std::string DATA;
static std::vector<std::string> split(const std::string& s, char c) { std::vector<std::string> v; size_t a = 0; for (;;) { size_t b = s.find(c, a); v.push_back(s.substr(a, b - a)); if (b == std::string::npos) return v; a = b + 1; } }
static std::vector<std::string> unpacked(const std::string& file) {
  FILE* p = popen(("zstd -dcq --long=27 '" + file + "'").c_str(), "r"); if (!p) fail("zstd does not start"); std::string s; char b[1 << 16]; size_t n; while ((n = fread(b, 1, sizeof b, p)) > 0) s.append(b, n);
  if (pclose(p) || s.empty()) fail("not readable: " + file); s.pop_back(); return split(s, '\n');
}
static double fraction(const std::string& s) { size_t p = s.find('/'); return p == std::string::npos ? atof(s.c_str()) : atof(s.c_str()) / atof(s.c_str() + p + 1); }      // the ends are whole numbers over powers of 2
static Box box_of(const std::string* t) { double a = fraction(t[0]), b = fraction(t[1]), c = fraction(t[2]), d = fraction(t[3]); return {(a + b) / 2, (b - a) / 2, (c + d) / 2, (d - c) / 2, 1}; }
static Box side(Box b, int g) { b.chart = g < 2 ? 1 : -1; return b; }
// a root: a large box with the solutions at its centre to eight digits; their polynomials give the rough solutions of the leaves inside
struct Root {
  Box box; std::vector<std::array<C, 7>> f[4]; std::array<C, 2> u[4];
  std::vector<std::array<Poly, 7>> p[4]; std::array<Poly, 2> q[4]; std::unique_ptr<std::once_flag[]> done[4];
  template <int N> static void follow(const Box& b, const C* rough, Poly* P) { C z[N]; std::copy(rough, rough + N, z); centre<N>(b, z, 10); Values v[N]; track<N>(b, z, v); for (int k = 0; k < N; k++) P[k] = fourier(v[k]); }
  const Poly* record(int g, int j) { std::call_once(done[g][j + 1], [&] { follow<7>(side(box, g), f[g][j].data(), p[g][j].data()); }); return p[g][j].data(); }
  const Poly* group(int g) { std::call_once(done[g][0], [&] { follow<2>(side(box, g), u[g].data(), q[g].data()); }); return q[g].data(); }
};
static std::map<std::string, Root> ROOT;
struct Row { std::vector<std::string> w; int yk = 0, sk = 0; I rad[7], kill[4]; bool h = false; std::vector<double> rough; };
struct Rows { Row u; std::vector<Row> r; };
struct Entry { std::string id, root, tag; Box box; };
static std::vector<Entry> LEAVES; static std::map<std::string, int> BYTAG;
static std::map<std::string, std::array<Rows, 4>> ROWS; static std::mutex LOCK; static std::set<std::string> READ;
static I big(const std::string& s) { I v = 0; for (char c : s) v = v * 10 + (c - '0'); return v; }
static void read_rows(const std::string& root) {
  std::lock_guard<std::mutex> l(LOCK); if (!READ.insert(root).second) return;
  for (auto& line : unpacked(DATA + "/records_" + root + ".tsv.zst")) {
    auto t = split(line, '\t'); auto& G = ROWS[root + "_" + t[0]][atoi(t[1].c_str())]; Row r; r.w = split(t[2], ' '); if (t.size() == 3) { G.u = r; continue; }
    r.yk = atoi(t[3].c_str()); r.sk = atoi(t[4].c_str()); if (t[5] == "-") for (I& x : r.rad) x = 1048576; else { auto v = split(t[5], ' '); for (int k = 0; k < 7; k++) r.rad[k] = big(v[k]); }
    auto v = split(t[6], ' '); if (v[0] == "H") r.h = true, v[0] = "2"; for (int k = 0; k < 4; k++) r.kill[k] = big(v[k]); if (t.size() > 7) for (auto& x : split(t[7], ' ')) r.rough.push_back(atof(x.c_str()));
    G.r.push_back(r);
  }
}
static void read_data() {
  read_equations(DATA + "/equations.txt"); std::ifstream f(DATA + "/leaves.tsv"); std::string l;
  while (std::getline(f, l)) { auto t = split(l, '\t'); Entry e; e.id = t[0]; e.root = t[1]; e.box = box_of(&t[2]); for (char c : e.id) if (c != '_') e.tag += c; BYTAG[e.tag] = LEAVES.size(); LEAVES.push_back(e); }
  for (auto& s : unpacked(DATA + "/roots.tsv.zst")) {
    auto t = split(s, '\t'); Root& R = ROOT[t[0]]; if (t[1] == "box") { R.box = box_of(&t[2]); continue; }
    int g = atoi(t[2].c_str()); auto v = split(t[3], ' '); if (t[1] == "u") for (int k = 0; k < 2; k++) R.u[g][k] = {atof(v[2 * k].c_str()), atof(v[2 * k + 1].c_str())}; else { std::array<C, 7> a; for (int k = 0; k < 7; k++) a[k] = {atof(v[2 * k].c_str()), atof(v[2 * k + 1].c_str())}; R.f[g].push_back(a); }
  }
  for (auto& e : ROOT) for (int g = 0; g < 4; g++) e.second.p[g].resize(e.second.f[g].size()), e.second.done[g].reset(new std::once_flag[e.second.f[g].size() + 1]);
}
static const int COARSE[6][2] = {{0, 8}, {1, 8}, {1, 12}, {2, 16}, {3, 24}, {5, 32}};      // the kinds of rounding: degree, binary digits; 6 = none
template <int N> static void rough_at(const Root& R, const Entry& e, const Poly* P, C* z) { double a = (e.box.rc - R.box.rc) / R.box.rh, b = (e.box.ec - R.box.ec) / R.box.eh; for (int k = 0; k < N; k++) z[k] = value(P[k], a, b); }
template <int N> static void start_of(const Box& b, const C* rough, const Row& r, C* z) { C y[N]; std::copy(rough, rough + N, y); centre<N>(b, y, 10); C2 x[N]; exact<N>(b, y, x); for (int k = 0; k < N; k++) z[k] = {start_value(r.w[2 * k], x[k].r), start_value(r.w[2 * k + 1], x[k].i)}; }
struct Work { Leaf L; Entry e; std::vector<char> state[4]; char ustate[4] = {0, 0, 0, 0}; std::array<Rows, 4>* rows; Root* root; };
static void begin(Work& w, const Entry& e) { w.e = e; w.L.id = e.id; w.L.tag = e.tag; w.L.box = e.box; read_rows(e.root); w.rows = &ROWS.at(e.id); w.root = &ROOT.at(e.root); for (int g = 0; g < 4; g++) w.L.g[g].r.resize((*w.rows)[g].r.size()), w.state[g].assign((*w.rows)[g].r.size(), 0); for (int g = 0; g < 4; g++) for (size_t j = 0; j < w.L.g[g].r.size(); j++) { auto& r = w.L.g[g].r[j]; auto& t = (*w.rows)[g].r[j]; r.h = t.h; std::copy(t.rad, t.rad + 7, r.rad); std::copy(t.kill, t.kill + 4, r.kill); } }
static void need_group(Work& w, int g) { if (w.ustate[g]) return; w.ustate[g] = 1; Box b = side(w.e.box, g); C y[2], z[2]; rough_at<2>(*w.root, w.e, w.root->group(g), y); start_of<2>(b, y, (*w.rows)[g].u, z); Values v[2]; Poly P[2]; track<2>(b, z, v); for (int k = 0; k < 2; k++) P[k] = fourier(v[k]), w.L.g[g].u[k] = whole(P[k]); inverse_polynomials<2>(b, P, w.L.g[g].y); }
static void need_record(Work& w, int g, int j, bool full) {
  char& s = w.state[g][j]; if (s == 2 || (s == 1 && !full)) return; Record& r = w.L.g[g].r[j]; const Row& t = (*w.rows)[g].r[j]; Box b = side(w.e.box, g); C y[7], z[7];
  if (t.rough.empty()) rough_at<7>(*w.root, w.e, w.root->record(g, j), y); else for (int k = 0; k < 7; k++) y[k] = {t.rough[2 * k], t.rough[2 * k + 1]};
  start_of<7>(b, y, t, z); Values v[7]; Poly P[7]; track<7>(b, z, v); for (int k = 0; k < 7; k++) P[k] = fourier(v[k]), r.p[k] = whole(P[k]); s = 1; if (!full) return;
  inverse_polynomials<7>(b, P, r.y); seeds(b, r.p, r.s); if (t.yk < 6) for (auto& x : r.y) coarse(x, COARSE[t.yk][0], COARSE[t.yk][1]); if (t.sk < 6) for (auto& x : r.s) coarse(x, COARSE[t.sk][0], COARSE[t.sk][1]); s = 2;
}
static std::vector<std::string> modules(const Entry& e) {
  std::vector<std::string> v; const std::string a = "PStarBridgeFarRec" + e.tag, h = "PStarBridgeFarHost" + e.tag; for (int g = 0; g < 4; g++) { std::string G = "G" + std::to_string(g); for (int k = 0; k < 4; k++) v.push_back(a + G + "C" + std::to_string(k) + "_v1"); for (int p = 0; p < 2; p++) v.push_back(a + G + "P" + std::to_string(p) + "_v1"); v.push_back(h + G + "_v1"); }
  v.push_back(a + "U_v1"); v.push_back(h + "_v1"); return v;
}
static std::string text_of(Work& w, const std::string& m) {
  std::string t = m.substr(0, m.size() - 3); bool host = t.compare(0, 18, "PStarBridgeFarHost") == 0; t = t.substr((host ? 18 : 17) + w.e.tag.size()); int n;
  if (host) return t.empty() ? leaf_joint(w.L) : group_joint(w.L, t[1] - '0');
  if (t == "U") { for (int g = 0; g < 4; g++) need_group(w, g); return group_module(w.L); }
  int g = t[1] - '0', k = t[3] - '0'; n = w.L.g[g].r.size(); if (t[2] == 'P') { for (int j = 0; j < n; j++) need_record(w, g, j, false); return pair_module(w.L, g, k); }
  need_group(w, g); for (int j = k * CHUNK; j < n && j < (k + 1) * CHUNK; j++) need_record(w, g, j, true); return chunk_module(w.L, g, k);
}
int main(int c, char** v) {
  if (c < 3) fail("see the first lines of far_records.cpp"); DATA = v[1]; std::string mode = v[2]; read_data(); std::map<int, std::vector<std::string>> todo; int a = mode == "all" ? 4 : 3, K = c > a + 1 ? atoi(v[a]) : 0, N = c > a + 1 ? atoi(v[a + 1]) : 1; if (mode != "write" && (N < 1 || K < 0 || K >= N)) fail("the shares of N are numbered from 0 to N-1");
  if (mode == "names") { for (auto& e : LEAVES) for (auto& m : modules(e)) puts(m.c_str()); return 0; }
  if (mode == "write") {
    if (c < 5) fail("write OUT LIST"); std::ifstream f(v[4]); std::string m;
    while (std::getline(f, m)) { if (m.empty()) continue; size_t p = m.compare(0, 18, "PStarBridgeFarHost") == 0 ? 18 : 17, q = p; while (q < m.size() && m[q] != 'G' && m[q] != 'U' && m[q] != '_') q++; auto i = BYTAG.find(m.size() > p ? m.substr(p, q - p) : ""); bool ok = i != BYTAG.end(); if (ok) { auto M = modules(LEAVES[i->second]); ok = std::find(M.begin(), M.end(), m) != M.end(); } if (!ok) fail("not a module of this folder: " + m); todo[i->second].push_back(m); }
  } else if (mode == "all" || mode == "sums") { if (mode == "all" && c < 4) fail("all OUT"); for (size_t i = K; i < LEAVES.size(); i += N) todo[i] = modules(LEAVES[i]); } else fail("unknown: " + mode);
  std::vector<std::pair<int, std::vector<std::string>>> jobs(todo.begin(), todo.end()); std::atomic<size_t> next{0}; std::mutex out; const char* e = getenv("THREADS"); int nt = std::max(1, std::min((int)jobs.size(), e ? atoi(e) : (int)std::thread::hardware_concurrency())); std::vector<std::thread> T;
  if (jobs.size() > 8) {                                     // many boxes: first the solutions over the larger boxes, side by side
    std::set<std::string> need; for (auto& j : jobs) need.insert(LEAVES[j.first].root); std::vector<std::pair<Root*, std::pair<int, int>>> q; for (auto& r : need) for (int g = 0; g < 4; g++) for (int k = -1; k < (int)ROOT[r].f[g].size(); k++) q.push_back({&ROOT[r], {g, k}});
    for (int t = 0; t < nt; t++) T.emplace_back([&] { for (size_t n; (n = next++) < q.size();) if (q[n].second.second < 0) q[n].first->group(q[n].second.first); else q[n].first->record(q[n].second.first, q[n].second.second); });
    for (auto& t : T) t.join(); T.clear(); next = 0;
  }
  for (int t = 0; t < nt; t++) T.emplace_back([&] { for (size_t n; (n = next++) < jobs.size();) {
    auto w = std::make_unique<Work>(); begin(*w, LEAVES[jobs[n].first]);
    for (auto& m : jobs[n].second) {
      std::string x = text_of(*w, m); if (mode == "sums") { std::string s = sha256(x); std::lock_guard<std::mutex> l(out); printf("%s\t%s\n", m.c_str(), s.c_str()); fflush(stdout); continue; }
      std::string f = std::string(v[3]) + "/" + m + ".lean", p = f + "." + std::to_string(getpid()); { std::ofstream o(p, std::ios::binary); o << x; if (!o) fail("cannot write " + p); } if (rename(p.c_str(), f.c_str())) fail("cannot write " + f);
    }
  } });
  for (auto& t : T) t.join();
}
